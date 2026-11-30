#!/usr/bin/env python3
"""第28轮任意E数面积、NDN根数坐标、奇偶障碍与只读见证测试。"""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.coordinates import ndn_coordinates as ndn
from typeb.chains import two_e_intervals


ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("read_only_ndn", ROOT / "测试" / "只读NDN验证.py")
READ_ONLY = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(READ_ONLY)


class RoundTwentyEightTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.small_path = Path(cls.temp.name) / "small.json"
        cls.small = ndn.build_analysis(3, 3, 3)
        cls.small_path.write_text(json.dumps(cls.small, ensure_ascii=False, indent=2) + "\n")

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def test_area_formula_and_two_E_specialization(self):
        rows = ndn.verify_area(6)
        self.assertEqual(sum(row["paths_checked"] for row in rows), 1274)
        a = (5, 2, 5)
        self.assertEqual(ndn.area_from_signature(7, a), 49 - 3 - 2 - 10)
        self.assertEqual(ndn.area_from_signature(7, a), 34)

    def test_stable_endpoint_screen_is_not_existence(self):
        n = 9
        a = (n, 2, n - 4)
        self.assertTrue(ndn.stable_endpoint_equation(a, 3, n - 3))
        self.assertFalse(ndn.stable_endpoint_equation(a, 3, n - 2))
        self.assertFalse(self.small["metadata"]["stable_endpoint_test_proves_chain_existence"])

    def test_area_lattice_and_old_slide(self):
        self.assertEqual([ndn.area_lattice_rank(e) for e in range(6)], [0, 0, 1, 2, 3, 4])
        self.assertEqual(ndn.area_preserving_difference((4, 4, 4), (5, 2, 5)), (-1, 2, -1))
        with self.assertRaises(ndn.VerificationError):
            ndn.area_preserving_difference((4, 3, 5), (5, 2, 5))

    def test_root_rows_specialize_to_old_two_E_model(self):
        for n, a, b, d in two_e_intervals.admissible_signatures(7):
            with self.subTest(n=n, a=a, b=b, d=d):
                self.assertEqual(ndn.root_rows(n, (a, b, d)),
                                 two_e_intervals.root_chains(n, a, b, d))
                self.assertEqual(ndn.linear_extension_count((a, b, d)),
                                 two_e_intervals.linear_extension_count(n, a, b, d))
                self.assertEqual(ndn.linear_extension_count((a, b, d), first_nn=True),
                                 two_e_intervals.linear_extension_count(n, a, b, d, first_01=True))

    def test_corrected_coordinate_and_terminal_merge(self):
        a = (2, 1, 1)
        self.assertEqual(ndn.root_count_word(a, (0, 0, 0)), "NENENE")
        self.assertEqual(ndn.root_count_word(a, (1, 0, 0)), "NNEENE")
        self.assertEqual(ndn.root_count_word(a, (1, 1, 1)), "NNENEN")
        self.assertEqual(ndn.root_count_word((2, 1), (0, 0)), "NENE")
        self.assertEqual(ndn.root_count_word((2, 1), (0, 1)), "NENN")
        with self.assertRaises(ndn.VerificationError):
            ndn.root_count_word(a, (0, 0))

    def test_exhaustive_counts_and_first_NN(self):
        rows = ndn.verify_exhaustive(4)
        self.assertEqual([(r["linear_extensions_exhausted"], r["root_count_states_checked"])
                          for r in rows], [(23, 106), (301, 1804)])
        self.assertEqual([r["first_NN_linear_extensions_exhausted"] for r in rows], [11, 119])

    def test_parameter_step_and_parity_scope(self):
        even = ndn.ndn_parameter_step(8, 2, 3, 40, 2)
        odd = ndn.ndn_parameter_step(8, 1, 3, 40, 2)
        self.assertEqual((even["m_new"], even["L_new"], even["r_new"], even["k_new"]),
                         (3, 53, 3, 6))
        self.assertEqual(odd["r_new"].denominator, 2)
        self.assertEqual(odd["k_new"].denominator, 2)
        self.assertFalse(self.small["metadata"]["odd_E_obstruction_excludes_other_recurrences"])

    def test_small_independent_witness(self):
        result = READ_ONLY.verify_witness(self.small_path)
        self.assertEqual(result["area_paths_checked"], 28)
        self.assertEqual(result["exhaustive_linear_extensions_checked"], 23)
        self.assertEqual(result["new_chains_added"], 0)
        with self.assertRaises(READ_ONLY.VerificationError):
            READ_ONLY.verify_witness(self.small_path, "0" * 64)

    def test_tampered_area_rows_coordinates_and_witness_are_rejected(self):
        mutations = []

        def area(raw):
            raw["area_regression"][0]["paths_checked"] += 1
        mutations.append(("area", area))

        def rows(raw):
            raw["NDN_regression"][0]["root_rows_sha256"] = "0" * 64
        mutations.append(("root_rows", rows))

        def coordinates(raw):
            raw["NDN_regression"][0]["coordinate_words_sha256"] = "0" * 64
        mutations.append(("coordinates", coordinates))

        def representative(raw):
            raw["representative_coordinates"][0]["root_rows"] = []
        mutations.append(("representative", representative))

        def boundary(raw):
            raw["metadata"]["chain_count_or_coverage_changed"] = True
        mutations.append(("boundary", boundary))

        for name, mutate in mutations:
            with self.subTest(name=name):
                raw = copy.deepcopy(self.small)
                mutate(raw)
                path = Path(self.temp.name) / f"tampered-{name}.json"
                path.write_text(json.dumps(raw, ensure_ascii=False))
                with self.assertRaises(READ_ONLY.VerificationError):
                    READ_ONLY.verify_witness(path)

    def test_cli_overwrite_and_optimized_read_only(self):
        output = Path(self.temp.name) / "cli.json"
        command = [sys.executable, str(ROOT / "src/typeb/coordinates/ndn_coordinates.py"),
                   "--max-n", "3", "--exhaustive-max-n", "3", "--parameter-max-n", "3",
                   "--output", str(output)]
        subprocess.run(command, cwd=ROOT, check=True, capture_output=True, text=True)
        refused = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        self.assertNotEqual(refused.returncode, 0)
        digest = hashlib.sha256(output.read_bytes()).hexdigest()
        for optimization in ([], ["-O"]):
            checked = subprocess.run(
                [sys.executable, *optimization, str(ROOT / "测试" / "只读NDN验证.py"),
                 str(output), "--sha256", digest],
                cwd=ROOT, check=True, capture_output=True, text=True,
            )
            self.assertEqual(json.loads(checked.stdout)["sha256"], digest)
        rejected = subprocess.run([sys.executable, "-O", str(ROOT / "src/typeb/coordinates/ndn_coordinates.py"),
                                   "--verify", str(output)], cwd=ROOT, capture_output=True)
        self.assertNotEqual(rejected.returncode, 0)


if __name__ == "__main__":
    unittest.main()
