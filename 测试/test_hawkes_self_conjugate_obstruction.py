"""第186轮聚焦验收：Hawkes 对合的自共轭中心闭包任意阶障碍。"""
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

from typeb.transport import hawkes_self_conjugate_obstruction as obstruction

WITNESS = ROOT / "见证/运输/hawkes-self-conjugate-obstruction.json"
INDEPENDENT = ROOT / "测试/只读Hawkes自共轭障碍验证.py"
EXPECTED_SHA256 = "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"
EXPECTED_BYTES = 19376


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round186HawkesSelfConjugateObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = obstruction.build_analysis()

    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python(
            "src/typeb/transport/hawkes_self_conjugate_obstruction.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 186)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(report["summary"], self.result["summary"])
        self.assertEqual(raw, obstruction.canonical_bytes(self.result))

    def test_02_independent_standard_library_byte_identity(self) -> None:
        result = run_python("测试/只读Hawkes自共轭障碍验证.py")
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
        result = run_python("测试/只读Hawkes自共轭障碍验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")

    def test_04_coordinate_identity_and_explicit_H_B_formulas(self) -> None:
        for n in (1, 2, 3, 4, 5, 10, 20, 50):
            M = n * (2 * n - 1)
            brow = obstruction.family_replay(n, "B")
            self.assertEqual(brow["source_word"], "NE" * (n - 1) + "NN")
            self.assertEqual(brow["area_vector"], obstruction.expected_b_vector(n))
            self.assertEqual(brow["gamma"], list(obstruction.punctured_staircase(n)))
            self.assertEqual(brow["type_b_area"], 1)
            self.assertEqual((brow["dyck_area"], brow["dyck_dinv"],
                              brow["hawkes_deficit"]), (1, M - n, n - 1))
            self.assertTrue(brow["area_transport_identity"])
            self.assertEqual(brow["dyck_area"],
                             2 * brow["type_b_area"] + brow["mu_length"] - n)
            if n >= 2:
                hrow = obstruction.family_replay(n, "H")
                self.assertEqual(hrow["source_word"], "N" * (2 * n - 1) + "E")
                self.assertEqual(hrow["area_vector"], obstruction.expected_h_vector(n))
                self.assertEqual(hrow["gamma"], [1])
                self.assertEqual(hrow["type_b_area"], n * n - 1)
                self.assertEqual((hrow["dyck_area"], hrow["dyck_dinv"],
                                  hrow["hawkes_deficit"]), (M - 1, 1, 0))
                self.assertEqual((hrow["required_image_area"],
                                  hrow["required_image_dinv"],
                                  hrow["required_image_deficit"]), (1, M - 1, 0))
                self.assertTrue(hrow["area_transport_identity"])
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("A=2 area_B(D)+len(mu)-n", theorem["coordinate_identity"])
        self.assertIn("(A,J,defc)=(M-1,1,0)", theorem["near_full_formula"])

    def test_05_unique_self_conjugate_area_one_and_second_order_witness(self) -> None:
        for n in range(1, 5):
            row = obstruction.verify_type_a_order(n)
            M = n * (2 * n - 1)
            self.assertEqual(row["all_type_a_dyck_words_checked"],
                             math.comb(4 * n, 2 * n) // (2 * n + 1))
            self.assertEqual(row["self_conjugate_dyck_words_checked"], math.comb(2 * n, n))
            self.assertEqual(row["area_one_self_conjugate_count"], 1)
            self.assertEqual(row["area_one_dinv"], M - n)
            self.assertEqual(row["area_one_deficit"], n - 1)
            self.assertEqual(row["hawkes_required_area_one_deficit_zero_count"], int(n == 1))
        for n in range(1, 7):
            row = obstruction.verify_type_b_order(n)
            self.assertEqual(row["type_b_paths_checked"], math.comb(2 * n, n))
            self.assertEqual(row["distinct_central_closures"], math.comb(2 * n, n))
            self.assertEqual(row["area_one_source_words"], [obstruction.b_word(n)])
            self.assertEqual(row["area_one_dinv_values"], [n * (2 * n - 1) - n])
        h2 = obstruction.family_replay(2, "H")
        b2 = obstruction.family_replay(2, "B")
        self.assertEqual(h2["central_closure"], "NNNENEEE")
        self.assertEqual((h2["dyck_area"], h2["dyck_dinv"], h2["hawkes_deficit"]),
                         (5, 1, 0))
        self.assertEqual(b2["central_closure"], "NENNEENE")
        self.assertEqual((b2["dyck_area"], b2["dyck_dinv"], b2["hawkes_deficit"]),
                         (1, 4, 1))

    def test_06_arbitrary_order_exclusion_is_not_finite_enumeration(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["direct_restriction_excluded_for_all_n_at_least"], 2)
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertFalse(theorem["saved_target_used"])
        self.assertFalse(theorem["solver_used"])
        self.assertIn("image of Sigma(H_n) is not centrally closed Type B",
                      theorem["conclusion"])
        self.assertIn("J=M-n and deficit n-1", theorem["conclusion"])
        for n in (2, 3, 4, 10, 50, 1000):
            M = n * (2 * n - 1)
            self.assertNotEqual(M - n, M - 1)
            self.assertNotEqual(n - 1, 0)

    def test_07_finite_census_and_summary(self) -> None:
        b_rows = self.result["finite_type_b_verification"]
        a_rows = self.result["finite_type_a_verification"]
        self.assertEqual([row["type_b_paths_checked"] for row in b_rows],
                         [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["all_type_a_dyck_words_checked"] for row in a_rows],
                         [2, 14, 132, 1430])
        self.assertEqual([row["self_conjugate_dyck_words_checked"] for row in a_rows],
                         [2, 6, 20, 70])
        self.assertTrue(all(row["area_one_self_conjugate_count"] == 1
                            for row in b_rows + a_rows))
        summary = self.result["summary"]
        self.assertEqual(summary["type_b_paths_checked_per_order_sum"], 1274)
        self.assertEqual(summary["type_a_dyck_words_checked_per_order_sum"], 1578)
        self.assertEqual(summary["type_a_self_conjugate_words_checked_per_order_sum"], 98)
        self.assertEqual(summary["closed_form_family_records"], 22)
        self.assertEqual(summary["closed_form_family_replay_orders"],
                         list(range(2, 11)) + [20, 50])

    def test_08_metadata_rational_scope_and_original_problem_boundary(self) -> None:
        metadata = self.result["metadata"]
        self.assertEqual(metadata["literature"][0]["version"], "arXiv:2609.21403v4")
        self.assertFalse(metadata["hawkes_involution_reimplemented"])
        self.assertFalse(metadata["third_party_full_text_added_to_repository"])
        self.assertIn("does not construct a rational area-dinv involution",
                      metadata["literature"][0]["rational_section_scope"])
        self.assertIn("new folding or projection", self.result["evidence_boundary"]["scope"])
        self.assertIn("not evidence for a Type-B", self.result["evidence_boundary"]["rational_scope"])
        for key in ("saved_target_coefficients_used", "solver_used",
                    "rational_area_dinv_involution_constructed_by_cited_section",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])

    def test_09_optimized_refusal_overwrite_refusal_tamper_and_old_hashes(self) -> None:
        refused = run_python(
            "src/typeb/transport/hawkes_self_conjugate_obstruction.py", "--verify",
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
            "cross-type-zeta-coarea-obstruction.json": (
                28608, "b55e75a6d8dabd532ff562d49f002be7ed9926c4f8cef53d799dcfdff768b77d"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
        }
        for name, (size, digest) in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual(len(raw), size, name)
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest, name)

    def test_10_registry_documentation_navigation_and_no_forbidden_scan(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        claims = {claim["id"]: claim for claim in registry["claims"]}
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(claims), 300)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        for claim_id in ("T284", "T285", "T286"):
            claim = claims[claim_id]
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/hawkes-self-conjugate-obstruction.json",
                "sha256": EXPECTED_SHA256,
            }])
        document = (ROOT / "文档/定理/Hawkes自共轭对合障碍.md").read_text(encoding="utf-8")
        for text in ("第192节", "定理192.1", "H_n=N^{2n-1}E", "B_n=(NE)^{n-1}NN",
                     "M_n-n", "n-1", "未读取保存目标", "不自动开始第187轮",
                     "不制作更新包", "rational area–dinv 对合"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读Hawkes自共轭障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/hawkes_self_conjugate_obstruction.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果.md", "第186轮"),
            (ROOT / "文档/路线图.md", "当前全局路线裁决（第186轮）"),
            (ROOT / "文档/定理/README.md", "Hawkes自共轭对合障碍.md"),
            (ROOT / "文档/复现.md", "第186轮聚焦验收记录"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))
        for path in (ROOT / "src/typeb/transport/hawkes_self_conjugate_obstruction.py",
                     INDEPENDENT):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")


if __name__ == "__main__":
    unittest.main()
