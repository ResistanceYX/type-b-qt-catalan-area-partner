"""第187轮聚焦验收：Durfee 方阵一次纤维与联合对称任意阶障碍。"""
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

from typeb.transport import durfee_square_fiber_obstruction as obstruction

WITNESS = ROOT / "见证/运输/durfee-square-fiber-obstruction.json"
INDEPENDENT = ROOT / "测试/只读Durfee方阵纤维障碍验证.py"
EXPECTED_SHA256 = "773f08f52e3ce4d541ac3c9e2843f9dbfe075f7c83be32c88bd7caeb4a0c6c77"
EXPECTED_BYTES = 30304
BASE_REGISTRY_SHA256 = "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b"
BASE_OVERVIEW_SHA256 = "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503"


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round187DurfeeSquareFiberObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = obstruction.build_analysis()

    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python(
            "src/typeb/transport/durfee_square_fiber_obstruction.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 187)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(report["summary"], self.result["summary"])
        self.assertEqual(raw, obstruction.canonical_bytes(self.result))

    def test_02_independent_standard_library_byte_identity(self) -> None:
        result = run_python("测试/只读Durfee方阵纤维障碍验证.py")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        self.assertEqual(result.stdout, obstruction.canonical_bytes(self.result))
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("import typeb", source)
        self.assertNotIn("from typeb", source)
        for text in ("load_saved_target", "read_target", "target_polynomial"):
            self.assertNotIn(text, source)
        for text in ("read_bytes(", "write_bytes(", "read_text(", "write_text(", "open("):
            self.assertNotIn(text, source)

    def test_03_independent_optimized_mode_byte_identity(self) -> None:
        result = run_python("测试/只读Durfee方阵纤维障碍验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")

    def test_04_durfee_side_and_east_count_identity(self) -> None:
        for n in (1, 2, 3, 4, 10, 20, 50):
            for family in ("Z", "F", "B"):
                row = obstruction.family_replay(n, family)
                self.assertTrue(row["closed_form_matches"])
                self.assertEqual(row["durfee_side"], row["east_count"])
                self.assertEqual(row["durfee_statistic"], row["east_count"] ** 2)
            if n >= 2:
                row = obstruction.family_replay(n, "H")
                self.assertEqual((row["area"], row["durfee_statistic"]), (n * n - 1, 1))
            for k in (1, n, 2 * n - 1):
                row = obstruction.family_replay(n, "P", k)
                self.assertEqual(row["mu"], [k])
                self.assertEqual((row["area"], row["durfee_statistic"]),
                                 (n * n - k, 1))
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("Durfee", theorem["durfee_identity"])
        self.assertIn("len(mu)=e", theorem["east_count_identity"])
        self.assertIn("C(2n,e)-C(2n,e-1)", theorem["complete_durfee_marginal"])

    def test_05_ballot_marginal_and_finite_census(self) -> None:
        expected_histograms = [
            [1, 1], [1, 3, 2], [1, 5, 9, 5], [1, 7, 20, 28, 14],
            [1, 9, 35, 75, 90, 42], [1, 11, 54, 154, 275, 297, 132],
        ]
        rows = self.result["finite_verification"]
        self.assertEqual([row["paths_checked"] for row in rows], [2, 6, 20, 70, 252, 924])
        for n, row, expected in zip(range(1, 7), rows, expected_histograms):
            actual = [row["east_histogram"][str(e)] for e in range(n + 1)]
            self.assertEqual(actual, expected)
            self.assertEqual(actual, [obstruction.ballot_count(n, e) for e in range(n + 1)])
            self.assertEqual(sum(actual), math.comb(2 * n, n))
            self.assertTrue(row["ballot_formula_matches"])
            self.assertTrue(row["durfee_side_equals_east_count_for_every_path"])
        self.assertEqual(self.result["summary"]["paths_checked_per_order_sum"], 1274)
        self.assertEqual(self.result["summary"]["closed_form_family_records"], 120)

    def test_06_one_part_and_area_one_complete_fibers(self) -> None:
        for n in range(1, 7):
            row = self.result["finite_verification"][n - 1]
            self.assertEqual(row["durfee_one_count"], 2 * n - 1)
            self.assertEqual(row["area_one_count"], n)
            self.assertEqual(row["durfee_one_words"],
                             sorted(obstruction.one_part_word(n, k)
                                    for k in range(1, 2 * n)))
            expected_area_one = {str((n - 1) ** 2): 1}
            if n >= 2:
                expected_area_one[str(n * n)] = n - 1
            self.assertEqual(row["area_one_durfee_histogram"], expected_area_one)
            for k in range(1, 2 * n):
                self.assertTrue(obstruction.family_replay(n, "P", k)["closed_form_matches"])
            if n >= 2:
                for j in range(n - 1):
                    replay = obstruction.family_replay(n, "A", j)
                    self.assertEqual(replay["area"], 1)
                    self.assertEqual(replay["durfee_statistic"], n * n)
            replay = obstruction.family_replay(n, "B")
            self.assertEqual((replay["area"], replay["durfee_statistic"]),
                             (1, (n - 1) ** 2))

    def test_07_two_arbitrary_order_exclusions_and_second_order(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["direct_exclusion_for_all_n_at_least"], 2)
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertFalse(theorem["saved_target_used"])
        self.assertFalse(theorem["solver_used"])
        self.assertIn("2n-1 and n", theorem["one_fiber_exclusion"])
        self.assertIn("unique full-area path", theorem["joint_cell_exclusion"])
        for n in (2, 3, 4, 10, 50, 1000):
            self.assertNotEqual(2 * n - 1, n)
            self.assertGreater(n - 1, 0)
        for n in (2, 3, 4, 10, 50):
            full = obstruction.family_replay(n, "F")
            self.assertEqual((full["area"], full["durfee_statistic"]), (n * n, 0))
        table = {(row["word"], row["area"], row["durfee_statistic"])
                 for row in self.result["second_order_table"]}
        self.assertEqual(table, {
            ("NENE", 0, 4), ("NENN", 1, 1), ("NNEE", 1, 4),
            ("NNEN", 2, 1), ("NNNE", 3, 1), ("NNNN", 4, 0),
        })
        self.assertIn(("NNEE", 1, 4), table)
        self.assertNotIn(("NNNN", 4, 1), table)

    def test_08_optimized_refusal_overwrite_refusal_tamper_and_old_hashes(self) -> None:
        refused = run_python(
            "src/typeb/transport/durfee_square_fiber_obstruction.py", "--verify",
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
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
        }
        for name, (size, digest) in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual(len(raw), size, name)
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest, name)

    def test_09_second_volume_registry_and_base_volume_freeze(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(), BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(), BASE_OVERVIEW_SHA256)
        base = yaml.safe_load(base_path.read_text(encoding="utf-8"))
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(base["snapshot"]["through_round"], 186)
        self.assertIsNone(base["snapshot"]["segment"])
        self.assertEqual(len(base["claims"]), 300)
        current_round = registry["snapshot"]["through_round"]
        self.assertGreaterEqual(current_round, 193)
        self.assertEqual(registry["snapshot"]["segment"], 2)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertEqual([claim["id"] for claim in registry["claims"][:20]],
                         [f"T{number}" for number in range(287, 307)])
        for claim in registry["claims"][:3]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/durfee-square-fiber-obstruction.json",
                "sha256": EXPECTED_SHA256,
            }])
        checked = run_python("测试/检查登记02.py")
        self.assertEqual(checked.returncode, 0, checked.stderr.decode())
        report = json.loads(checked.stdout)
        expected_segment_witnesses = sum(
            len(claim["witnesses"]) for claim in registry["claims"])
        self.assertEqual(report["through_round"], current_round)
        self.assertEqual(
            (report["combined_claims"],
             report["segment_witness_hash_records_checked"]),
            (len(base["claims"]) + len(registry["claims"]), expected_segment_witnesses))
        base_checked = run_python("测试/检查登记.py")
        self.assertEqual(base_checked.returncode, 0, base_checked.stderr.decode())
        base_report = json.loads(base_checked.stdout)
        self.assertEqual((base_report["claims_checked"],
                          base_report["witness_hash_records_checked"]), (300, 294))

    def test_10_documentation_navigation_and_no_forbidden_scan(self) -> None:
        document = (ROOT / "文档/定理/Durfee方阵一次纤维障碍.md").read_text(encoding="utf-8")
        for text in ("第193节", "定理193.1", "定理193.2", "2n-1", "P_{n,k}",
                     "A_{n,j}", "B_n=(NE)^{n-1}NN", "Durfee 主构造、正式见证和独立验证不读取保存目标",
                     "不自动开始第188轮", "不制作更新包"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读Durfee方阵纤维障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/durfee_square_fiber_obstruction.py", "--verify")', quick)
        self.assertIn('run("测试/检查登记02.py")', quick)
        current_round = yaml.safe_load(
            (ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))["snapshot"]["through_round"]
        for path, text in (
            (ROOT / "README.md", f"当前正式成果到第{current_round}轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "README.md", "成果02.md"),
            (ROOT / "成果02.md", "第187轮"),
            (ROOT / "文档/路线图02.md", f"当前全局路线裁决（第{current_round}轮）"),
            (ROOT / "文档/定理/README02.md", "Durfee方阵一次纤维障碍.md"),
            (ROOT / "文档/复现02.md", "第187轮聚焦验收记录"),
            (ROOT / "思维过程/第187轮-2026-12-07.md", "第187轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))
        for path in (ROOT / "src/typeb/transport/durfee_square_fiber_obstruction.py",
                     INDEPENDENT):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])


if __name__ == "__main__":
    unittest.main()
