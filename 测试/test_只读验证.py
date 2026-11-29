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
WITNESS = ROOT / "extra-multiplicity.json"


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


if __name__ == "__main__":
    unittest.main()
