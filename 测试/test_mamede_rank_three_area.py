#!/usr/bin/env python3
"""Focused round-177 tests; no repository-wide test collection is executed."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import mamede_rank_three_area as r3

ROOT = Path(__file__).resolve().parents[1]
INDEPENDENT = ROOT / "测试" / "只读Mamede秩三面积验证.py"


class MamedeRankThreeAreaTest(unittest.TestCase):
    def test_formal_witness_replays(self):
        result = r3.verify_witness()
        self.assertEqual(result["summary"]["rank_three_antichains_checked"], 1742)
        self.assertFalse(result["summary"]["original_problem_solved"])

    def test_independent_standard_library_verifier(self):
        completed = subprocess.run(
            [sys.executable, str(INDEPENDENT)], cwd=ROOT, check=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.assertEqual(completed.stdout, r3.DEFAULT_WITNESS.read_bytes())

    def test_independent_optimized_verifier(self):
        completed = subprocess.run(
            [sys.executable, "-O", str(INDEPENDENT)], cwd=ROOT, check=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.assertEqual(completed.stdout, r3.DEFAULT_WITNESS.read_bytes())

    def test_support_collision_regression_and_pair_table(self):
        interface = r3.interface_regressions()
        self.assertEqual([row["output_area"] for row in interface["records"]], [26, 22])
        self.assertNotEqual(interface["records"][0]["w"], interface["records"][1]["w"])
        self.assertEqual(r3.verify_pair_regression()["rank_two_antichains_checked"], 812)

    def test_round_175_and_176_witnesses_unchanged(self):
        expected = {
            "mamede-rank-one-area.json":
                "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b",
            "mamede-rank-two-area.json":
                "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06",
        }
        for name, digest in expected.items():
            raw = (ROOT / "见证" / "运输" / name).read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest)

    def test_optimized_main_and_overwrite_are_refused(self):
        environment = os.environ.copy()
        environment["PYTHONPATH"] = str(ROOT / "src")
        completed = subprocess.run(
            [sys.executable, "-O", "src/typeb/transport/mamede_rank_three_area.py", "--verify"],
            cwd=ROOT, env=environment, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.assertEqual(completed.returncode, 2)
        with self.assertRaises(r3.VerificationError):
            r3.write_new({}, r3.DEFAULT_WITNESS)


if __name__ == "__main__":
    unittest.main()
