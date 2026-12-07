"""第183轮聚焦验收：显式 NC→NN 重建、任意阶逆等式与统计量边界。"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_arbitrary_rank_area as area
from typeb.transport import mamede_rank_three_area as previous
from typeb.transport import mamede_rubey_stump_bijection as rs
from typeb.transport import mamede_rubey_stump_explicit_inverse as inverse

WITNESS = ROOT / "见证/运输/mamede-rubey-stump-explicit-inverse.json"
INDEPENDENT = ROOT / "测试/只读MamedeRubeyStump显式逆通道验证.py"
EXPECTED_SHA256 = "6f8f2c1649a3aa7e062870a469cd87f61424f727d255307f6ffe3e949185d2e9"
EXPECTED_BYTES = 16893


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round183ExplicitInverseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = inverse.build_analysis()

    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python("src/typeb/transport/mamede_rubey_stump_explicit_inverse.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 183)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(report["summary"], self.result["summary"])
        self.assertEqual(raw, inverse.canonical_bytes(self.result))

    def test_02_independent_euclidean_verifier_byte_identity(self) -> None:
        result = run_python("测试/只读MamedeRubeyStump显式逆通道验证.py")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        self.assertEqual(result.stdout, inverse.canonical_bytes(self.result))
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("import typeb", source)
        self.assertNotIn("from typeb", source)

    def test_03_independent_optimized_mode_byte_identity(self) -> None:
        result = run_python("测试/只读MamedeRubeyStump显式逆通道验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")

    def test_04_full_opener_formula_and_root_decoding(self) -> None:
        rows = [inverse.full_opener_replay(n) for n in (1, 2, 3, 4, 5)]
        self.assertEqual([row["zero_opener"] for row in rows], [1, None, 1, None, 1])
        self.assertEqual(rows[1]["mixed_pairs"], [[1, 2]])
        self.assertEqual(rows[2]["mixed_pairs"], [[2, 3]])
        self.assertEqual(rows[3]["mixed_pairs"], [[1, 4], [2, 3]])
        self.assertEqual(rows[4]["mixed_pairs"], [[2, 5], [3, 4]])
        for row in rows:
            self.assertEqual(row["nestings"], 0)
        n = 5
        partition, trace = inverse.reconstruct_nn(
            n, frozenset(range(1, n + 1)), frozenset())
        alpha = inverse.rs_nn_partition_to_antichain(n, partition)
        self.assertEqual(alpha, previous.canonical_antichain(n, (
            ("sum", 3, 2), ("sum", 4, 1), ("short", 5, 0))))
        u = previous.product_roots(n, alpha)
        self.assertEqual(rs.transform_partition(n, rs.cycle_partition(u), rs.rho_label), partition)
        self.assertEqual(trace["zero_opener"], 1)

    def test_05_arbitrary_order_inverse_theorem_does_not_use_or_repair_g(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["proved_for_all_n_at_least"], 1)
        self.assertFalse(theorem["uses_printed_inverse_g"])
        self.assertFalse(theorem["repairs_printed_inverse_g"])
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertIn("f(I(w))=w", theorem["statement"])
        self.assertIn("I(f(alpha))=alpha", theorem["statement"])
        self.assertIn("NC uniqueness", theorem["inverse_proof"])
        self.assertIn("NN uniqueness", theorem["inverse_proof"])
        metadata = self.result["metadata"]
        self.assertFalse(metadata["printed_inverse_g_called"])
        self.assertFalse(metadata["printed_inverse_g_repaired"])
        self.assertFalse(metadata["third_party_full_text_added_to_repository"])

    def test_06_finite_census_and_roundtrip_counts(self) -> None:
        rows = self.result["finite_verification"]
        self.assertEqual([row["nn_antichains_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["nc_elements_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        for row in rows:
            for key in ("rs_root_decoder_checks", "nn_to_nc_to_nn_roundtrips",
                        "nc_to_nn_to_nc_roundtrips", "configuration_preservation_checks",
                        "zero_block_and_nonzero_mixed_pair_checks", "rank_configuration_formula_checks",
                        "nc_nesting_to_nn_crossing_checks", "area_transport_checks"):
                self.assertEqual(row[key], row["nn_antichains_checked"], key)
        summary = self.result["summary"]
        self.assertEqual(summary["nn_antichains_checked"], 1274)
        self.assertEqual(summary["nc_to_nn_to_nc_roundtrips"], 1274)
        self.assertEqual(summary["signed_permutations_scanned_for_nc"], 50362)
        self.assertEqual(summary["fixed_point_family_replay_orders"], [7, 8, 50])
        self.assertIn("not the proof", self.result["evidence_boundary"]["arbitrary_order"])

    def test_07_round_181_counterexample_family_returns_original_antichain(self) -> None:
        for n in (7, 8, 50):
            w = inverse.embedded_permutation(n)
            self.assertTrue(kd.is_noncrossing(w))
            self.assertEqual(inverse.explicit_inverse_from_nc(w), inverse.embedded_antichain(n))
        seven = self.result["round_181_fixed_point_family_replays"][0]
        self.assertEqual(seven["recovered"], ["e4+e3", "e5-e1", "e6-e2", "e7-e3"])
        self.assertEqual(seven["reconstruction_trace"]["positive_arcs"],
                         [[1, 5], [2, 6], [3, 7]])
        self.assertEqual(seven["reconstruction_trace"]["mixed_pairs"], [[4, 5]])
        self.assertEqual(seven["area"], 33)
        self.assertFalse(seven["printed_inverse_g_called"])
        self.assertFalse(seven["printed_inverse_g_repaired"])

    def test_08_statistics_direction_and_source_calibration(self) -> None:
        calibration = self.result["source_figure_calibration"]
        self.assertEqual(calibration["counted_nestings"], 3)
        self.assertFalse(calibration["zero_arc_can_trigger_short_exclusion_alone"])
        transport = self.result["statistic_transport"]
        self.assertIn("ne_NC(pi)=cr_NN(H(pi))", transport["nc_to_nn_nontrivial"])
        self.assertIn("0=ne_NN(H(pi))", transport["nc_to_nn_complementary_zero"])
        self.assertIn("cr_NN(tau)=ne_NC(H inverse(tau))", transport["inverse_nontrivial"])
        self.assertIn("No unrestricted", transport["restriction_scope"])
        w = (2, 1, -3)
        alpha, nc, nn, trace = inverse.explicit_inverse_parts(w)
        self.assertEqual(inverse.crossings_and_nestings(3, nc), (0, 2))
        self.assertEqual(inverse.crossings_and_nestings(3, nn), (2, 0))
        self.assertEqual(alpha, previous.canonical_antichain(3, (("short", 2, 0), ("difference", 3, 1))))
        self.assertEqual(previous.product_roots(3, area.mamede_map(3, alpha)), w)

    def test_09_optimized_refusal_overwrite_refusal_tamper_and_old_hashes(self) -> None:
        refused = run_python("src/typeb/transport/mamede_rubey_stump_explicit_inverse.py", "--verify",
                             optimized=True)
        self.assertEqual(refused.returncode, 2)
        self.assertIn(b"optimized mode is refused", refused.stderr)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(b"do not overwrite\n")
            with self.assertRaises(inverse.VerificationError):
                inverse.write_new(self.result, path)
            self.assertEqual(path.read_bytes(), b"do not overwrite\n")
            changed = json.loads(WITNESS.read_text(encoding="utf-8"))
            changed["summary"]["printed_inverse_g_repaired"] = True
            path.write_bytes(inverse.canonical_bytes(changed))
            with self.assertRaises(inverse.VerificationError):
                inverse.verify_witness(path)
        expected = {
            "mamede-rank-one-area.json": (15997, "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b"),
            "mamede-rank-two-area.json": (26768, "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06"),
            "mamede-rank-three-area.json": (11425, "2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973"),
            "mamede-arbitrary-rank-area.json": (12517, "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f"),
            "mamede-literal-inverse-obstruction.json": (7552, "0b4291f1a17301c51af55137a2eb897eb922666ddc965c3ef7580b0ff4f5e2a4"),
            "mamede-cycle-variant-closure.json": (12129, "38e131bf6ea0a0326cef9d2985a02b9a1e69b43a5528926db88a1b38eeac92c5"),
            "mamede-source-assertion-audit.json": (10456, "3fdbb8b3d98e16ccea1144639ee0e7d56be7f6f82ce21e5624d98afe660633a4"),
            "mamede-rubey-stump-bijection.json": (11441, "0000943549a9c029273df5de7eab6d26258c8c77741757ac71b031d66c2bb643"),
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
        for claim_id in ("T275", "T276", "T277"):
            claim = claims[claim_id]
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/mamede-rubey-stump-explicit-inverse.json",
                "sha256": EXPECTED_SHA256,
            }])
        document = (ROOT / "文档/定理/MamedeRubeyStump显式逆通道.md").read_text(encoding="utf-8")
        for text in ("第189节", "定理189.1", "定理189.2", "ne_{NC}(\\pi)=cr_{NN}(H(\\pi))",
                     "第181轮", "不使用、不修复", "不自动开始第184轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读MamedeRubeyStump显式逆通道验证.py")', quick)
        self.assertIn('run("src/typeb/transport/mamede_rubey_stump_explicit_inverse.py", "--verify")', quick)
        for path in (ROOT / "src/typeb/transport/mamede_rubey_stump_explicit_inverse.py", INDEPENDENT):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")


if __name__ == "__main__":
    unittest.main()
