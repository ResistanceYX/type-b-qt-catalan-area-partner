#!/usr/bin/env python3
"""第167轮聚焦验收：带号双对角配对、任意阶端点障碍与独立见证。"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.transport import signed_diagonal_dinv as signed

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "signed-diagonal-dinv.json"
INDEPENDENT = ROOT / "测试" / "只读带号双对角Dinv验证.py"
EXPECTED_HASH = "ab59814d5d7ab4a1c8ff2c8d7d741511d90c6e9bf901c53e01bf61b7ee9eb498"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


class Round167Tests(unittest.TestCase):
    def test_01_direct_rank_examples(self) -> None:
        self.assertEqual(signed.rank_data("NENENE")["signed_ranks"], [0, 0, 0])
        self.assertEqual(signed.rank_data("NNNNNN")["signed_ranks"],
                         [0, 1, 2, -3, -2, -1])
        self.assertEqual(signed.rank_data("NNNNNE")["signed_ranks"],
                         [0, 1, 2, -3, -2])
        self.assertEqual(signed.rank_data("NNEENN")["signed_ranks"], [0, 1, 0, -1])

    def test_02_pair_profile_matches_published_formula(self) -> None:
        for n in range(1, 5):
            for word in signed.research.enumerate_paths(n):
                row = signed.path_record(word)
                self.assertEqual(row["statistic"], signed.dinv_b(row["signed_ranks"]))
                self.assertEqual(row["statistic"],
                                 signed.profile_total(row["pair_profile"]))

    def test_03_zero_endpoint_closed_form_and_pair_census(self) -> None:
        for n in range(1, 51):
            row = signed.endpoint_certificate(n)["endpoints"]["zero"]
            self.assertEqual(row["statistic"], n * n)
            self.assertEqual(row["pair_profile"]["self_zero"], n)
            self.assertEqual(row["pair_profile"]["LL"]["equal"], n * (n - 1) // 2)
            self.assertEqual(row["pair_profile"]["LL"]["opposite"], n * (n - 1) // 2)
            self.assertTrue(row["passes_necessary_value"])

    def test_04_full_endpoint_closed_form(self) -> None:
        for n in range(1, 51):
            row = signed.endpoint_certificate(n)["endpoints"]["full"]
            self.assertEqual(row["statistic"], 1 if n == 1 else 4 * n - 2)
            self.assertGreater(row["statistic"], 0)
            self.assertFalse(row["passes_necessary_value"])

    def test_05_high_endpoint_closed_form(self) -> None:
        expected = {1: 1, 2: 4, 3: 7, 4: 11, 5: 15, 50: 195}
        for n in range(1, 51):
            row = signed.endpoint_certificate(n)["endpoints"]["high"]
            formula = 1 if n == 1 else 4 if n == 2 else 4 * n - 5
            self.assertEqual(row["statistic"], formula)
            if n in expected:
                self.assertEqual(row["statistic"], expected[n])
            self.assertEqual(row["passes_necessary_value"], n == 1)

    def test_06_origin_self_term_is_arbitrary_order_obstruction(self) -> None:
        for n in range(1, 101):
            full = signed.path_record("N" * (2 * n))
            self.assertEqual(full["signed_ranks"][0], 0)
            self.assertEqual(full["pair_profile"]["self_zero"], 1)
            self.assertGreaterEqual(full["statistic"], 1)
            self.assertNotEqual(full["statistic"],
                                signed.necessary_endpoint_values(n)["full"])

    def test_07_exact_typed_pair_census(self) -> None:
        for n in range(1, 31):
            certificate = signed.endpoint_certificate(n)
            for name in ("zero", "full", "high"):
                self.assertEqual(certificate["endpoints"][name]["pair_profile"],
                                 signed.expected_endpoint_profile(name, n))

    def test_08_main_witness_rebuild_and_hash(self) -> None:
        result = signed.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), 125102)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"]["paths_checked"], 17576)
        self.assertEqual(result["summary"]["joint_cells_checked"], 2906)
        self.assertEqual(result["summary"]["closed_form_orders_checked"], 50)
        self.assertEqual(result["summary"]["partner_candidates_constructed"], 0)

    def test_09_independent_stdlib_replay(self) -> None:
        subprocess.run([sys.executable, str(INDEPENDENT)], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)

    def test_10_independent_optimized_replay(self) -> None:
        subprocess.run([sys.executable, "-O", str(INDEPENDENT)], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)

    def test_11_main_rebuild_and_optimized_refusal(self) -> None:
        command = [sys.executable, str(ROOT / "src/typeb/transport/signed_diagonal_dinv.py"),
                   "--verify"]
        subprocess.run(command, cwd=ROOT, env=environment(), check=True,
                       capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", *command[1:]], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)

    def test_12_refuses_overwrite_and_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            signed.write_new({"round": 167}, output)
            with self.assertRaises(signed.VerificationError):
                signed.write_new({"round": 168}, output)
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["paths_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(signed.canonical_bytes(saved))
            with self.assertRaises(signed.VerificationError):
                signed.verify_witness(tampered)

    def test_13_no_saved_target_or_solver_dependency(self) -> None:
        for path in (ROOT / "src/typeb/transport/signed_diagonal_dinv.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_polynomials", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
        result = signed.verify_witness()
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertFalse(result["metadata"]["solver_used"])
        self.assertFalse(result["metadata"]["central_closure_or_zeta_used"])

    def test_14_registry_and_documentation(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(registry["claims"]), 300)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T228", "T229"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/带号双对角Dinv端点障碍.md").read_text()
        self.assertIn("公开未检出", theorem)
        self.assertIn("4n-2", theorem)
        self.assertIn("原点自项", theorem)
        self.assertIn("不开始第168轮", theorem)

    def test_15_previous_unique_witnesses_unchanged(self) -> None:
        expected = {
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
