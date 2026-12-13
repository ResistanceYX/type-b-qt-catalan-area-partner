from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_raney_slot_expansion.py"
INDEPENDENT_PATH = ROOT / "测试/只读OblomkovRaney槽位展开验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-raney-slot-expansion.json"
EXPECTED_WITNESS_SHA256 = "c8b9c02d44c53a30f873aefe9abcfcf3fb6f630a9938dbbd6f8e3bb9beaad066"
EXPECTED_MAIN_SHA256 = "21db20535865082f48357ce04f4dfc578802fb29065092f946ebc09aa36b55f1"
EXPECTED_INDEPENDENT_SHA256 = "c42232f875f65cae937096ab7121f63aff9da26e85f0b9b811d6c690a60778d7"


def load_module():
    spec = importlib.util.spec_from_file_location("round242_slot_expansion", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class RaneySlotExpansionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = load_module()
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_witness_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 142059)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual(self.saved["round"], 242)
        self.assertEqual(self.saved["section"], 248)
        boundary = self.saved["scope_boundary"]
        self.assertIn("unweighted", boundary)
        self.assertIn("general weighted Q-interface", boundary)
        self.assertIn("Pointwise expansion failure is not an aggregate counterexample", boundary)
        self.assertIn("explicitly delimited finite permutation obstruction", boundary)
        self.assertIn("arbitrary-k kernel formula", boundary)
        self.assertIn("natural area partner", boundary)
        self.assertIn("No round 243 is started", boundary)

    def test_02_expansion_inverse_rebuild_and_marks(self):
        regression = self.saved["expansion_regression"]
        self.assertEqual(len(regression["systems"]), 80)
        self.assertEqual(regression["total_marked_records"], 3688)
        for factors in self.m.factor_configurations(2, 4):
            for offset in range(-2, 3):
                p = 2 + offset
                for mark in range(len(self.m.dyck_components(factors[p]))):
                    expanded = self.m.expand_factors(factors, offset, mark)
                    restored, recovered = self.m.inverse_expanded_factors(expanded, offset)
                    self.assertEqual(restored, factors)
                    self.assertEqual(recovered, mark)
                    self.assertEqual(self.m.raney_rebuild(expanded),
                                     self.m.expand_word(self.m.raney_rebuild(factors),
                                                        offset, mark))

    def test_03_pointwise_counterexamples_do_not_refute_aggregate_candidates(self):
        examples = self.saved["explicit_defect_examples"]
        central = examples["central_expansion_pointwise_failure"]
        self.assertEqual((central["source"], central["mark"], central["target"]),
                         ("100101", 0, "100011"))
        self.assertEqual((central["source_U"], central["required_transport_exponent"],
                          central["target_U"]), (5, 6, 5))
        returned = examples["return_expansion_pointwise_failure"]
        self.assertEqual((returned["source"], returned["mark"], returned["target"]),
                         ("1001", 0, "0011"))
        self.assertEqual((returned["source_U"], returned["central_components"],
                          returned["return_transport_exponent"], returned["target_U"]),
                         (2, 0, 3, 4))
        guard = examples["smallest_B_two_defect_cancellation"]
        self.assertEqual((guard["m"], guard["d"]), (2, 1))
        self.assertEqual(guard["B_base_defect"], [[3, -1], [4, 1]])
        self.assertEqual(guard["B_lift_defect"], [[3, 1], [4, -1]])
        self.assertEqual(guard["B_two_defect_sum"], [])
        self.assertNotEqual(guard["B_base_defect"], [])
        self.assertNotEqual(guard["B_lift_defect"], [])

    def test_04_A_single_defect_and_B_two_defect_decompositions(self):
        rows = self.saved["finite_defect_census"]
        self.assertEqual(len(rows), 27)
        for row in rows:
            self.assertTrue(row["A_base_equals_Q_d"])
            self.assertEqual(row["A_candidate_residual"], [])
            if row["d"]:
                self.assertEqual(row["B_two_defect_sum"], [])
                self.assertEqual(row["B_candidate_residual"], [])
                self.assertEqual(row["A_full_minus_B_full"], [])
        self.assertTrue(self.saved["verification_summary"][
            "finite_computation_is_not_arbitrary_order_weighted_proof"])

    def test_05_complete_fixed_five_slot_permutation_obstruction(self):
        obstruction = self.saved["depth_one_permutation_obstruction"]
        self.assertEqual(obstruction["marked_record_count"], 26)
        self.assertEqual(obstruction["permutations_tested"], 120)
        self.assertEqual(obstruction["weight_comparisons"], 3120)
        self.assertEqual(obstruction["surviving_permutations"], 0)
        self.assertEqual(len(obstruction["failures"]), 120)
        survivor = [2, 3, 1, 0, 4]
        failure = next(row for row in obstruction["failures"]
                       if row["permutation"] == survivor)
        self.assertEqual(failure["first_failure"]["source_word"], "01100101")
        self.assertEqual(failure["first_failure"]["central_mark"], 1)
        self.assertEqual(failure["first_failure"]["expected_transport_exponent"], 10)
        self.assertEqual(failure["first_failure"]["permuted_U"], 11)
        self.assertEqual(failure["first_failure"]["permuted_factors"],
                         ["", "", "1100", "", ""])
        self.assertEqual(failure["matching_records"], 22)

    def test_06_saved_counts_and_four_end_canonical_outputs(self):
        expected = {
            "expansion_systems": 80,
            "expansion_marked_records": 3688,
            "depth_one_marked_records": 26,
            "depth_one_permutations": 120,
            "depth_one_weight_comparisons": 3120,
            "finite_defect_layers": 27,
        }
        for key, value in expected.items():
            self.assertEqual(self.saved["verification_summary"][key], value, key)
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_raney_slot_expansion"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_07_refuse_overwrite_detect_tampering_and_keep_one_witness(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 243
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-raney-slot-expansion*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_08_preserve_rounds_236_through_241(self):
        expected = {
            "src/typeb/transport/oblomkov_raney_kernel_recursion.py": "2fdbd6775e4696e83bd5ec496ea813a3e1552e28c0f69577222d6c4eddaaa3b4",
            "测试/只读OblomkovRaney核递归验证.py": "77bbd5b1a1c6d0d20619393cc81e577c77056110ceb0a095296a1a0972ffc2b5",
            "见证/运输/oblomkov-raney-kernel-recursion.json": "a8b5303d933f9fcf8ae104f5b19d48864eb37f4ab310c6e1951dbe35fbffdb61",
            "src/typeb/transport/oblomkov_raney_orbit_coordinate_jump.py": "131cf1fdf5201ff4372459be7a7f79ee760fe518fc8ff02df5af93479e25759f",
            "测试/只读OblomkovRaney轨道坐标跳跃验证.py": "612ada09cd4ef247fe411e8204a505c850f440e5cecb0e4e3cbaa490bcab8117",
            "见证/运输/oblomkov-raney-orbit-coordinate-jump.json": "5a4c8cbe129ff82b6238bb204bac4ae4b9037a5592d41362c5a1c2eab4d09e2b",
            "src/typeb/transport/oblomkov_raney_orbit_initial_zerocut.py": "2018279a85dcab677dea752170aaa2cfa8b2ecd474f658adccbd3cd3a282b55a",
            "测试/只读OblomkovRaney轨道初值与零切口验证.py": "1aaef03e2653b409c043082bba6861dd9a26b2cc931e4e44e59f51e428bfb904",
            "见证/运输/oblomkov-raney-orbit-initial-zerocut.json": "6b852cf3bdd5567d54b071697f020a07aa2c59170f47420806a0d50da41a0c6e",
            "src/typeb/transport/oblomkov_raney_primitive_transfer.py": "d1442a05a8f3b6f7ab99b2bff2782e223dc9b01acb683314a798a1b781636c86",
            "测试/只读OblomkovRaney本原转移验证.py": "73aa5c6d1d84f8f93319472f361b9ac73be8022fc2177d4a9e9eafff18d1dd2f",
            "见证/运输/oblomkov-raney-primitive-transfer.json": "fe2e3433e4c85a3afe2dbfc6cd50169e52b0485469292bf961d5ceea459cd80c",
            "src/typeb/transport/oblomkov_raney_profile_transport.py": "0015f86733796f86c7be054043f7ebcf61b5db521bb66765869d8394f597cb16",
            "测试/只读OblomkovRaney剖面运输验证.py": "e536c425cd7c33dfbe7b559cafea49e99548391269d4709383c82d8e058e7729",
            "见证/运输/oblomkov-raney-profile-transport.json": "c1c243639cbd438c9425040376cf0cb9d4d246eea0ee47716bddb228e1cb559f",
            "src/typeb/transport/oblomkov_raney_residual_rank_obstruction.py": "3f0c27d961940e9161fdb6e539c931784eba37a3ec6920ba0693ef728129cfc5",
            "测试/只读OblomkovRaney残项秩障碍验证.py": "5f271d6a214a2b83da604bf837f6fbf51b1b7ecf9c688058e74b9fa2b2af7efd",
            "见证/运输/oblomkov-raney-residual-rank-obstruction.json": "38927d65f30f23cfb79f877e512b9f98bf5ea60d7ead0af138af36865eb1b0f3",
        }
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
