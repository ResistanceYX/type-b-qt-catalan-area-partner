#!/usr/bin/env python3
"""独立只读验证器的正负回归测试，仅使用标准库。"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "测试" / "只读验证.py"
WITNESS = ROOT / "见证/链族/extra-multiplicity.json"
M4_WITNESS = ROOT / "见证/链族/m4-chain.json"
M3_WITNESS = ROOT / "见证/链族/m3-chains.json"


class ReadOnlyVerifierTest(unittest.TestCase):
    def run_checker(self, path: Path, *options: str, optimized: bool = False):
        command = [sys.executable]
        if optimized:
            command.append("-O")
        command.extend([str(CHECKER), str(path), *options])
        return subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=False)

    def test_committed_witness(self):
        result = self.run_checker(WITNESS)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["chains_checked"], 64)
        self.assertEqual(report["vertices_checked"], 2909)
        self.assertEqual(report["edges_checked"], 2845)
        self.assertEqual(report["pairwise_intersections_checked"], 483)
        self.assertFalse(report["target_polynomial_read"])
        self.assertFalse(report["project_modules_imported"])

    def test_optimized_mode_does_not_skip_checks(self):
        result = self.run_checker(WITNESS, optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["chains_checked"], 64)

    def test_tampered_parameter_fails_under_optimized_mode(self):
        raw = json.loads(WITNESS.read_text())
        raw["cases"][0]["chains"][0]["m"] += 1
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered, optimized=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_tampered_cover_fails(self):
        raw = json.loads(WITNESS.read_text())
        chain = raw["cases"][0]["chains"][0]
        chain["paths"][1] = chain["paths"][0]
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_hash_mismatch_fails(self):
        result = self.run_checker(WITNESS, "--expect-sha256", "0" * 64)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SHA-256", result.stderr)

    def test_m4_committed_witness(self):
        result = self.run_checker(M4_WITNESS)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["witness_kind"], "M4_companion")
        self.assertEqual(report["chains_checked"], 68)
        self.assertEqual(report["vertices_checked"], 3067)
        self.assertEqual(report["edges_checked"], 2999)
        self.assertEqual(report["pairwise_intersections_checked"], 547)
        self.assertEqual(report["order_six_stable_strings_realized"], 10)

    def test_m4_optimized_mode_does_not_skip_checks(self):
        result = self.run_checker(M4_WITNESS, optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["chains_checked"], 68)

    def test_m4_tampered_parameter_fails_under_optimized_mode(self):
        raw = json.loads(M4_WITNESS.read_text())
        m4 = next(chain for chain in raw["cases"][0]["chains"] if chain["name"] == "M4_q1")
        m4["L"] += 1
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered-m4.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered, optimized=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_m4_tampered_path_fails(self):
        raw = json.loads(M4_WITNESS.read_text())
        m4 = next(chain for chain in raw["cases"][0]["chains"] if chain["name"] == "M4_q1")
        m4["paths"][1] = m4["paths"][0]
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered-m4-path.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_m4_hash_mismatch_fails(self):
        result = self.run_checker(M4_WITNESS, "--expect-sha256", "0" * 64)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SHA-256", result.stderr)

    def test_m3_committed_witness(self):
        result = self.run_checker(M3_WITNESS)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["witness_kind"], "M3_joint")
        self.assertEqual(report["chains_checked"], 76)
        self.assertEqual(report["vertices_checked"], 3407)
        self.assertEqual(report["edges_checked"], 3331)
        self.assertEqual(report["pairwise_intersections_checked"], 687)
        self.assertEqual(report["order_six_stable_strings_realized"], 12)
        self.assertEqual(report["affine_segment_pair_records_checked"], 1008)

    def test_m3_optimized_mode_does_not_skip_checks(self):
        result = self.run_checker(M3_WITNESS, optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["chains_checked"], 76)

    def test_m3_tampered_parameter_fails_under_optimized_mode(self):
        raw = json.loads(M3_WITNESS.read_text())
        m3 = next(chain for chain in raw["cases"][0]["chains"]
                  if chain["name"] == "M3_q1")
        m3["r"] += 1
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered-m3.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered, optimized=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_m3_tampered_path_fails(self):
        raw = json.loads(M3_WITNESS.read_text())
        m3 = next(chain for chain in raw["cases"][0]["chains"]
                  if chain["name"] == "M3_q2")
        m3["paths"][1] = m3["paths"][0]
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered-m3-path.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_m3_stable_zone_overclaim_fails(self):
        raw = json.loads(M3_WITNESS.read_text())
        raw["order_six_stable_status"]["stable_partition_formula_proved"] = True
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered-m3-stable.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered, optimized=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_m3_affine_certificate_tamper_fails(self):
        raw = json.loads(M3_WITNESS.read_text())
        raw["affine_disjointness_certificate"]["pair_certificates"][0][
            "real_infeasible"
        ] = False
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "altered-m3-certificate.json"
            altered.write_text(json.dumps(raw, ensure_ascii=False))
            result = self.run_checker(altered)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("验证失败", result.stderr)

    def test_m3_hash_mismatch_fails(self):
        result = self.run_checker(M3_WITNESS, "--expect-sha256", "0" * 64)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SHA-256", result.stderr)


if __name__ == "__main__":
    unittest.main()
