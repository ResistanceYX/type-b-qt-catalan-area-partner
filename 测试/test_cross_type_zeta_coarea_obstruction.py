"""第185轮聚焦验收：固定跨类型 zeta 余面积的任意阶近满障碍。"""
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

from typeb.transport import cross_type_zeta_coarea_obstruction as obstruction

WITNESS = ROOT / "见证/运输/cross-type-zeta-coarea-obstruction.json"
INDEPENDENT = ROOT / "测试/只读跨类型Zeta余面积障碍验证.py"
EXPECTED_SHA256 = "b55e75a6d8dabd532ff562d49f002be7ed9926c4f8cef53d799dcfdff768b77d"
EXPECTED_BYTES = 28608


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round185CrossTypeCoareaObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = obstruction.build_analysis()

    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python(
            "src/typeb/transport/cross_type_zeta_coarea_obstruction.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 185)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(report["summary"], self.result["summary"])
        self.assertEqual(raw, obstruction.canonical_bytes(self.result))

    def test_02_independent_standard_library_byte_identity(self) -> None:
        result = run_python("测试/只读跨类型Zeta余面积障碍验证.py")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        self.assertEqual(result.stdout, obstruction.canonical_bytes(self.result))
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("import typeb", source)
        self.assertNotIn("from typeb", source)
        self.assertNotIn("zeta_maps", source)
        for text in ("load_saved_target", "read_target", "target_polynomial"):
            self.assertNotIn(text, source)
        for text in ("read_bytes(", "write_bytes(", "read_text(", "write_text(", "open("):
            self.assertNotIn(text, source)

    def test_03_independent_optimized_mode_byte_identity(self) -> None:
        result = run_python("测试/只读跨类型Zeta余面积障碍验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")

    def test_04_zero_and_full_sources_cover_both_congruence_branches(self) -> None:
        for n in tuple(range(1, 11)) + (20, 50):
            zero = obstruction.family_replay(n, "zero")
            full = obstruction.family_replay(n, "full")
            self.assertEqual(zero["source_word"], "N" * n + "E" * n)
            self.assertEqual(full["source_word"], "EN" * n)
            self.assertEqual(zero["zeta_b_image"], "NE" * n)
            self.assertEqual(zero["zeta_c_image"], "NE" * n)
            self.assertEqual(full["zeta_b_image"], "N" * (2 * n))
            self.assertEqual(full["zeta_c_image"], "N" * (2 * n))
            self.assertEqual(zero["cross_raw_area"], 0)
            self.assertEqual(zero["cross_coarea"], n * n)
            self.assertEqual(full["cross_raw_area"], n * n)
            self.assertEqual(full["cross_coarea"], 0)
            self.assertFalse(zero["raw_area_necessary_endpoint_passes"])
            self.assertFalse(full["raw_area_necessary_endpoint_passes"])
            self.assertTrue(zero["coarea_necessary_endpoint_passes"])
            self.assertTrue(full["coarea_necessary_endpoint_passes"])
            ordinary = n % 4 in (0, 3)
            self.assertEqual(zero["mu_b"], list(range(-1, -n, -1)) +
                             ([-n] if ordinary else [n + 1]))
            self.assertEqual(full["mu_b"], [0] * n if ordinary else [0] * (n - 1) + [1])
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["raw_area_excluded_for_all_n_at_least"], 1)
        self.assertIn("Both congruence branches", theorem["zero_full_sources"])

    def test_05_near_full_source_transport_and_area_certificate(self) -> None:
        for n in tuple(range(2, 11)) + (20, 50):
            row = obstruction.family_replay(n, "near_full")
            image = "N" * (n - 1) + "E" + "N" * n
            self.assertEqual(row["source_word"], "EN" * (n - 2) + "EENN")
            self.assertEqual(row["lambda_e_before_each_n"],
                             list(range(1, n - 1)) + [n, n])
            self.assertEqual(row["zeta_b_image"], "N" * (2 * n - 1) + "E")
            self.assertEqual(row["zeta_c_image"], image)
            self.assertEqual(row["original_area"], n * n - 1)
            self.assertEqual(row["cross_raw_area"], n * n - n - 1)
            self.assertEqual(row["cross_coarea"], n + 1)
            self.assertEqual(row["necessary_partner_value"], 1)
            self.assertTrue(row["near_full_obstruction"])
            self.assertFalse(row["coarea_necessary_endpoint_passes"])
            expected_last = 0 if n % 4 in (0, 3) else 1
            self.assertEqual(row["mu_b"], [0] * (n - 2) + [1, expected_last])
            certificate = row["near_full_area_certificate"]
            self.assertEqual(certificate["first_triangle"], (n - 1) * (n - 2) // 2)
            self.assertEqual(certificate["middle_sum"], 2 * n - 3)
            self.assertEqual(certificate["second_triangle"], (n - 1) * (n - 2) // 2)
            self.assertEqual(certificate["total"], n * n - n - 1)
            self.assertEqual(certificate, obstruction.near_full_area_certificate(n, image))

    def test_06_arbitrary_order_exclusion_is_not_finite_enumeration(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["coarea_excluded_for_all_n_at_least"], 2)
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertFalse(theorem["saved_target_used"])
        self.assertFalse(theorem["solver_used"])
        self.assertIn("unique path of area n^2-1", theorem["conclusion"])
        self.assertIn("s_CB(H_n)=n+1", theorem["near_full_area_formula"])
        for n in (2, 3, 4, 5, 20, 50, 1000):
            self.assertNotEqual(n + 1, 1)
            self.assertEqual(n * n - (n * n - n - 1), n + 1)

    def test_07_finite_census_joint_cells_and_near_full_cells(self) -> None:
        rows = self.result["finite_verification"]
        self.assertEqual([row["balanced_words_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["coarea_joint_cells"] for row in rows],
                         [2, 6, 18, 51, 120, 266])
        expected_asymmetries = [
            None, [1, 3, 1, 0], [1, 7, 1, 0],
            [1, 14, 1, 0], [1, 23, 1, 0], [1, 34, 1, 0],
        ]
        self.assertEqual([row["coarea_first_asymmetry"] for row in rows],
                         expected_asymmetries)
        for row in rows:
            n = row["order"]
            count = math.comb(2 * n, n)
            self.assertEqual(row["path_objects_checked"], count)
            self.assertEqual(row["distinct_zeta_b_images"], count)
            self.assertEqual(row["distinct_zeta_c_images"], count)
            self.assertEqual(row["cross_zeta_composites_checked"], count)
            self.assertEqual(row["coarea_joint_is_symmetric"], n == 1)
            self.assertFalse(row["saved_target_compared"])
            if n >= 2:
                self.assertEqual(row["near_full_cell"], [n * n - 1, n + 1])
                self.assertEqual(row["near_full_cell_coefficient"], 1)
                self.assertEqual(row["necessary_near_full_cell_coefficient"], 0)
            else:
                self.assertIsNone(row["near_full_cell"])

    def test_08_summary_and_evidence_boundary(self) -> None:
        summary = self.result["summary"]
        self.assertEqual(summary["balanced_words_checked_per_order_sum"], 1274)
        self.assertEqual(summary["path_objects_checked_per_order_sum"], 1274)
        self.assertEqual(summary["cross_zeta_composites_checked"], 1274)
        self.assertEqual(summary["coarea_joint_cells_total"], 463)
        self.assertEqual(summary["near_full_forced_cell_checks"], 5)
        self.assertEqual(summary["closed_form_family_records"], 35)
        self.assertEqual(summary["cross_type_raw_area_excluded_for_all_n_at_least"], 1)
        self.assertEqual(summary["cross_type_coarea_excluded_for_all_n_at_least"], 2)
        for key in ("saved_target_coefficients_used", "solver_used",
                    "opposite_cross_type_orientation_scanned",
                    "weighted_or_endpoint_patched_variants_scanned",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[key])
        boundary = self.result["evidence_boundary"]["scope"]
        self.assertIn("Only the fixed Type-B-to-Type-C zeta transport", boundary)
        self.assertIn("opposite orientation", boundary)

    def test_09_optimized_refusal_overwrite_refusal_tamper_and_old_hashes(self) -> None:
        refused = run_python(
            "src/typeb/transport/cross_type_zeta_coarea_obstruction.py", "--verify",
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
            "mamede-rubey-stump-explicit-inverse.json": (
                16893, "6f8f2c1649a3aa7e062870a469cd87f61424f727d255307f6ffe3e949185d2e9"),
            "rubey-stump-statistic-partner-obstruction.json": (
                31954, "e6c38a493339405595f2d64df3f2c5421d3312e7264c2d6b0febfbcd9075c903"),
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
        for claim_id in ("T281", "T282", "T283"):
            claim = claims[claim_id]
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/cross-type-zeta-coarea-obstruction.json",
                "sha256": EXPECTED_SHA256,
            }])
        document = (ROOT / "文档/定理/跨类型Zeta余面积近满障碍.md").read_text(encoding="utf-8")
        for text in ("第191节", "定理191.1", "定理191.2", "W_n=(EN)^{n-2}E^2N^2",
                     "n^2-n-1", "不读取保存目标", "不自动开始第186轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读跨类型Zeta余面积障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/cross_type_zeta_coarea_obstruction.py", "--verify")', quick)
        for path in (ROOT / "src/typeb/transport/cross_type_zeta_coarea_obstruction.py",
                     INDEPENDENT):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")


if __name__ == "__main__":
    unittest.main()
