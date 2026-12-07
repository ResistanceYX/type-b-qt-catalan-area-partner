"""第184轮聚焦验收：RS 固定秩／nesting 的任意阶障碍与弧闭式。"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import rubey_stump_statistic_partner_obstruction as obstruction

WITNESS = ROOT / "见证/运输/rubey-stump-statistic-partner-obstruction.json"
INDEPENDENT = ROOT / "测试/只读RubeyStump统计量障碍验证.py"
EXPECTED_SHA256 = "e6c38a493339405595f2d64df3f2c5421d3312e7264c2d6b0febfbcd9075c903"
EXPECTED_BYTES = 31954


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round184StatisticObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = obstruction.build_analysis()

    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python(
            "src/typeb/transport/rubey_stump_statistic_partner_obstruction.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 184)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(report["summary"], self.result["summary"])
        self.assertEqual(raw, obstruction.canonical_bytes(self.result))

    def test_02_independent_weak_interface_byte_identity(self) -> None:
        result = run_python("测试/只读RubeyStump统计量障碍验证.py")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        self.assertEqual(result.stdout, obstruction.canonical_bytes(self.result))
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("import typeb", source)
        self.assertNotIn("from typeb", source)
        self.assertNotIn("mamede_map", source)
        self.assertNotIn("rs_nn_partition_to_antichain", source)
        for text in ("read_bytes(", "write_bytes(", "read_text(", "write_text(", "open("):
            self.assertNotIn(text, source)

    def test_03_independent_optimized_mode_byte_identity(self) -> None:
        result = run_python("测试/只读RubeyStump统计量障碍验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")

    def test_04_zero_endpoint_excludes_rank_nesting_and_nn_crossing(self) -> None:
        for n in (1, 2, 3, 20, 50):
            row = obstruction.family_replay(n, "zero")
            self.assertEqual(row["w"], list(range(1, n + 1)))
            self.assertEqual(row["area"], 0)
            self.assertEqual(row["necessary_partner_value"], n * n)
            self.assertEqual(row["rank"], 0)
            self.assertEqual(row["nc_nesting"], 0)
            self.assertEqual(row["nn_crossing_after_explicit_inverse"], 0)
            self.assertFalse(row["rank_necessary_endpoint_passes"])
            self.assertFalse(row["nesting_necessary_endpoint_passes"])
            self.assertEqual(row["arc_structure"]["nesting_arc_count"], 0)
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["proved_for_all_n_at_least"], 1)
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertFalse(theorem["uses_printed_inverse_g"])
        self.assertFalse(theorem["repairs_printed_inverse_g"])
        self.assertIn("For every n>=1", theorem["conclusion"])

    def test_05_rank_marginal_and_area_one_fiber_obstruction(self) -> None:
        rows = self.result["finite_verification"]
        self.assertEqual([row["nc_elements_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        for row in rows:
            n = row["order"]
            self.assertEqual(row["rank_marginal"],
                             [[k, math.comb(n, k) ** 2] for k in range(n + 1)])
            self.assertEqual(row["area_one_coefficient"], n)
            self.assertEqual(row["rank_one_coefficient"], n * n)
            self.assertEqual(row["rank_marginal_equals_area_marginal"], n == 1)
            self.assertEqual(row["area_rank_joint_is_symmetric"], n == 1)
            if n >= 2:
                self.assertIsNotNone(row["area_rank_first_asymmetry"])
        self.assertEqual(self.result["summary"]["rank_marginal_obstruction_for_all_n_at_least"], 2)
        self.assertIn("binom(n,k)^2",
                      self.result["arbitrary_order_theorem"]["rank_marginal_obstruction"])

    def test_06_full_family_shift_arcs_and_short_exclusions(self) -> None:
        for n in tuple(range(1, 11)) + (20, 50):
            row = obstruction.family_replay(n, "full")
            arc = row["arc_structure"]
            self.assertEqual(row["area"], n * n)
            self.assertEqual(row["rank"], (n + 1) // 2)
            self.assertEqual(row["nc_nesting"], (n - 1) // 2 if n % 2 else 0)
            self.assertEqual(arc["label_shift"], n + 1)
            self.assertEqual(arc["position_shift"], n + 1)
            self.assertEqual(arc["zero_opener"], (n + 1) // 2 if n % 2 else None)
            if n % 2 == 0:
                self.assertEqual(arc["geometric_nesting_pair_count"], 0)
        five = obstruction.family_replay(5, "full")["arc_structure"]
        self.assertEqual(five["counted_positive_openers"], [1, 2])
        self.assertEqual(five["special_excluded_mixed_openers"], [4, 5])
        self.assertEqual(five["geometric_nesting_pair_count"], 4)
        self.assertEqual(five["special_excluded_pair_count"], 2)
        self.assertEqual(five["counted_nestings"], 2)

    def test_07_near_full_label_and_position_shifts_are_distinct(self) -> None:
        for n in tuple(range(2, 11)) + (20, 50):
            row = obstruction.family_replay(n, "high")
            arc = row["arc_structure"]
            self.assertEqual(row["area"], n * n - 1)
            self.assertEqual(row["necessary_partner_value"], 1)
            self.assertEqual(row["rank"], n // 2)
            self.assertEqual(row["nc_nesting"], (n - 2) // 2 if n % 2 == 0 else 0)
            self.assertEqual(arc["label_shift"], n)
            self.assertEqual(arc["position_shift"], n + 2)
            self.assertEqual(arc["zero_opener"], n // 2 if n % 2 == 0 else None)
            if n % 2:
                self.assertEqual(arc["geometric_nesting_pair_count"], 0)
        four = obstruction.family_replay(4, "high")
        self.assertEqual(four["rs_nc_partition"],
                         [[-4], [-3, 1], [-2, 2], [-1, 3], [4]])
        arc = four["arc_structure"]
        self.assertEqual(arc["counted_positive_openers"], [1])
        self.assertEqual(arc["special_excluded_mixed_openers"], [3])
        self.assertEqual(arc["counted_nestings"], 1)
        self.assertTrue(four["nesting_necessary_endpoint_passes"])
        self.assertFalse(four["rank_necessary_endpoint_passes"])
        two = obstruction.family_replay(2, "high")
        self.assertTrue(two["rank_necessary_endpoint_passes"])
        self.assertFalse(two["nesting_necessary_endpoint_passes"])

    def test_08_finite_census_transport_and_joint_asymmetries(self) -> None:
        rows = self.result["finite_verification"]
        for row in rows:
            count = row["nc_elements_checked"]
            self.assertEqual(row["nc_nesting_to_nn_crossing_checks"], count)
            self.assertEqual(row["rank_reflection_and_configuration_checks"], count)
            self.assertEqual(row["rank_configuration_formula_checks"], count)
            self.assertFalse(row["area_nesting_joint_is_symmetric"])
            self.assertIsNotNone(row["area_nesting_first_asymmetry"])
        three = rows[2]
        self.assertEqual(three["nesting_marginal"], [[0, 17], [1, 1], [2, 2]])
        self.assertEqual(three["area_rank_first_asymmetry"], [3, 1, 2, 0])
        self.assertEqual(three["area_nesting_first_asymmetry"], [1, 0, 3, 0])
        summary = self.result["summary"]
        self.assertEqual(summary["nc_elements_checked_per_order_sum"], 1274)
        self.assertEqual(summary["signed_permutations_scanned_for_nc"], 50362)
        self.assertEqual(summary["closed_form_family_records"], 35)
        self.assertTrue(summary["nn_crossing_excluded_by_exact_transport"])
        self.assertFalse(summary["original_problem_solved"])

    def test_09_optimized_refusal_overwrite_refusal_tamper_and_old_hashes(self) -> None:
        refused = run_python(
            "src/typeb/transport/rubey_stump_statistic_partner_obstruction.py", "--verify",
            optimized=True)
        self.assertEqual(refused.returncode, 2)
        self.assertIn(b"optimized mode is refused", refused.stderr)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(b"do not overwrite\n")
            with self.assertRaises(obstruction.VerificationError):
                obstruction.write_new(self.result, path)
            self.assertEqual(path.read_bytes(), b"do not overwrite\n")
            changed = json.loads(WITNESS.read_text(encoding="utf-8"))
            changed["summary"]["original_problem_solved"] = True
            path.write_bytes(obstruction.canonical_bytes(changed))
            with self.assertRaises(obstruction.VerificationError):
                obstruction.verify_witness(path)
        expected = {
            "mamede-rank-one-area.json": (15997, "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b"),
            "mamede-rank-two-area.json": (26768, "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06"),
            "mamede-rank-three-area.json": (11425, "2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973"),
            "mamede-arbitrary-rank-area.json": (12517, "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f"),
            "mamede-literal-inverse-obstruction.json": (7552, "0b4291f1a17301c51af55137a2eb897eb922666ddc965c3ef7580b0ff4f5e2a4"),
            "mamede-cycle-variant-closure.json": (12129, "38e131bf6ea0a0326cef9d2985a02b9a1e69b43a5528926db88a1b38eeac92c5"),
            "mamede-source-assertion-audit.json": (10456, "3fdbb8b3d98e16ccea1144639ee0e7d56be7f6f82ce21e5624d98afe660633a4"),
            "mamede-rubey-stump-bijection.json": (11441, "0000943549a9c029273df5de7eab6d26258c8c77741757ac71b031d66c2bb643"),
            "mamede-rubey-stump-explicit-inverse.json": (16893, "6f8f2c1649a3aa7e062870a469cd87f61424f727d255307f6ffe3e949185d2e9"),
        }
        for name, (size, digest) in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual(len(raw), size, name)
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest, name)

    def test_10_registry_documentation_quick_entry_and_no_target(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        claims = {claim["id"]: claim for claim in registry["claims"]}
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(claims), 300)
        for claim_id in ("T278", "T279", "T280"):
            claim = claims[claim_id]
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/rubey-stump-statistic-partner-obstruction.json",
                "sha256": EXPECTED_SHA256,
            }])
        document = (ROOT / "文档/定理/RubeyStump统计量面积伴随障碍.md").read_text(encoding="utf-8")
        for text in ("第190节", "定理190.1", "定理190.2", "ne_{NC}(\\pi)=cr_{NN}(H(\\pi))",
                     "标签位移 \\(n\\)", "不读取保存目标", "不自动开始第185轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读RubeyStump统计量障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/rubey_stump_statistic_partner_obstruction.py", "--verify")', quick)
        for path in (ROOT / "src/typeb/transport/rubey_stump_statistic_partner_obstruction.py",
                     INDEPENDENT):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")


if __name__ == "__main__":
    unittest.main()
