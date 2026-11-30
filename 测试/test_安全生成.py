#!/usr/bin/env python3
"""生成防覆盖与提交目标字段的回归测试。"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


class SafeGenerationTest(unittest.TestCase):
    def run_module(self, module: str, *arguments: str):
        return subprocess.run(
            [sys.executable, module, *arguments],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )

    def test_regeneration_requires_explicit_output(self):
        for module in ("src/typeb/chains/fourteen_chains.py", "src/typeb/chains/companion_sequence.py", "src/typeb/chains/extra_multiplicity.py", "src/typeb/chains/m4_chain.py", "src/typeb/chains/m3_chains.py"):
            with self.subTest(module=module):
                result = self.run_module(module)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("explicit --output", result.stderr)

    def test_existing_committed_witness_is_not_overwritten(self):
        for module, witness in (
            ("src/typeb/chains/fourteen_chains.py", "见证/链族/fourteen-chains.json"),
            ("src/typeb/chains/companion_sequence.py", "见证/链族/companion-sequence.json"),
            ("src/typeb/chains/extra_multiplicity.py", "见证/链族/extra-multiplicity.json"),
            ("src/typeb/chains/m4_chain.py", "见证/链族/m4-chain.json"),
            ("src/typeb/chains/m3_chains.py", "见证/链族/m3-chains.json"),
        ):
            with self.subTest(module=module):
                path = ROOT / witness
                before = hashlib.sha256(path.read_bytes()).hexdigest()
                result = self.run_module(module, "--output", witness)
                after = hashlib.sha256(path.read_bytes()).hexdigest()
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("refusing to overwrite", result.stderr)
                self.assertEqual(before, after)


class TargetLabelTest(unittest.TestCase):
    def test_matches_committed_target_label(self):
        result = subprocess.run(
            [sys.executable, "src/typeb/core/research.py", "verify",
             "--polynomials", "data/polynomials.json",
             "--decompositions", "见证/分解/decompositions.json"],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("matches_committed_target", result.stdout)
        self.assertNotIn("exact_target", result.stdout)

    def test_target_mismatch_remains_active_under_optimized_mode(self):
        raw = json.loads((ROOT / "data" / "polynomials.json").read_text())
        case_n2 = next(case for case in raw["cases"] if case["n"] == 2)
        case_n2["terms"][0][2] += 1
        with tempfile.TemporaryDirectory() as directory:
            altered = Path(directory) / "targets.json"
            altered.write_text(json.dumps(raw))
            result = subprocess.run(
                [sys.executable, "-O", "src/typeb/core/research.py", "verify",
                 "--polynomials", str(altered),
                 "--decompositions", "见证/分解/decompositions.json"],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("VerificationError", result.stderr)


if __name__ == "__main__":
    unittest.main()
