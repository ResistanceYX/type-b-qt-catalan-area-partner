from __future__ import annotations

import ast
import collections
from fractions import Fraction
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import oblomkov_depth_three_delta_six_general_b_band_transport as band
from test_oblomkov_depth_three_delta_five_general_b_band_transport import (
    previous_core_hashes as round269_previous_core_hashes,
)

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_three_delta_six_general_b_band_transport.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度三delta六一般b分带运输验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-three-delta-six-general-b-band-transport.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度三delta六一般b分带运输.md"
EXPECTED_WITNESS_SHA256 = "b785ca754f538364aca085c1494fd52cb7c59447d85185909d8bdae99bc4b79e"
EXPECTED_MAIN_SHA256 = "33aa2b6379ce210c0eb95f678381667da88c214a48ee15447a447f9a37cfb677"
EXPECTED_INDEPENDENT_SHA256 = "72edf95a8cd70df5cde9874006c1c2e5bd714631764079bffbab7b1bb5b7e521"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def previous_core_hashes() -> dict[str, str]:
    expected = round269_previous_core_hashes()
    if len(expected) != 120:
        raise AssertionError(len(expected))
    expected.update({
        "src/typeb/transport/oblomkov_depth_three_delta_five_general_b_band_transport.py":
            "d507cf7e0505920def6a2fb4c9965194cdb1ba7ec8a57208f23b18931af5bf6f",
        "测试/只读Oblomkov深度三delta五一般b分带运输验证.py":
            "fe216f3af20d6249642a657669998dea89668a1745e40e4c307ec4f4be6353c1",
        "测试/test_oblomkov_depth_three_delta_five_general_b_band_transport.py":
            "b5ff7463278f6e19388c94fb339d9865ab09774e2aeb170e4752f97f10844c80",
        "见证/运输/oblomkov-depth-three-delta-five-general-b-band-transport.json":
            "3dfa460d0825ebfe34a94511409cb1debc8a7188f3e4b6a03c2a7b2bca40938a",
    })
    return expected


def nonzero(poly: dict[int, int]) -> dict[int, int]:
    return {exponent: coefficient for exponent, coefficient in poly.items() if coefficient}


def denominator_polynomial(denominator: collections.Counter) -> dict[int, int]:
    answer = {0: 1}
    for degree, multiplicity in sorted(denominator.items()):
        for _ in range(multiplicity):
            answer = nonzero(band.polynomial_multiply(answer, {0: 1, degree: -1}))
    return answer


def substitute_common_numerator(rows: list[list[int]], a: int, b: int) -> dict[int, int]:
    answer = collections.Counter()
    for exponent_x, exponent_y, exponent_z, coefficient in rows:
        answer[exponent_x + a * exponent_y + b * exponent_z] += coefficient
    return nonzero(answer)


def offset_polynomial(cell: dict, side: str) -> dict[int, int]:
    return {exponent: coefficient for exponent, coefficient in cell[f"{side}_offsets"]}


def evaluate_simplex(terms: list, N: int, x: int) -> Fraction:
    X = Fraction(x)
    answer = Fraction(0)
    for numerator, denominator, weight in terms:
        value = sum(Fraction(coefficient) * X ** exponent
                    for exponent, coefficient in numerator.items())
        value *= X ** (weight * N)
        for degree, multiplicity in denominator.items():
            value /= (1 - X ** degree) ** multiplicity
        answer += value
    return answer


class DepthThreeDeltaSixGeneralBBandTransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = band
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        raw = WITNESS_PATH.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(len(raw), 1842904)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(raw, self.m.canonical_bytes(saved))
        self.assertEqual(saved, self.analysis)
        self.assertEqual((saved["round"], saved["documentation_section"]), (270, 276))
        summary = saved["summary"]
        self.assertEqual(summary["band_rules"], 3473)
        self.assertEqual((summary["coordinate_cells"], summary["coordinate_records"]),
                         (36, 290730))
        self.assertEqual((summary["symbolic_rational_terms_per_side"],
                          summary["symbolic_common_numerator_terms"]), (10521, 90))
        self.assertEqual((summary["symbolic_difference_terms"],
                          summary["symbolic_nonzero_z_terms"]), (0, 0))
        for key in ("delta_six_general_band_formulas_all_orders_proved",
                    "delta_six_arbitrary_b_transport_all_orders_proved",
                    "delta_six_actual_b_independence_all_orders_proved",
                    "delta_six_adjacent_b_shift_all_orders_proved",
                    "delta_six_short_common_Laurent_closed_form_proved",
                    "finite_checks_are_not_arbitrary_order_proof",
                    "arbitrary_order_proof_is_symbolic_identity"):
            self.assertTrue(summary[key])
        for key in ("delta_six_record_permutation_constructed",
                    "delta_six_adjacent_b_cycle_basis_constructed",
                    "delta_at_least_seven_transport_all_orders_proved",
                    "arbitrary_delta_transport_all_orders_proved",
                    "fixed_inner_pair_transport_all_orders_proved",
                    "depth_three_source_transport_all_orders_proved",
                    "candidate234A_depth_two_proved", "candidate234B_depth_two_proved",
                    "candidate234_general_depth_proved", "arbitrary_k_kernel_formula_proved",
                    "target_four_branch_recursion_proved", "general_marginal_proved",
                    "natural_area_partner_found", "original_problem_solved",
                    "reads_saved_target_to_construct", "solver_used_to_construct",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "previous_witness_overwritten", "force_used",
                    "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("using only the Python standard library", independent)
        imported = []
        for node in ast.walk(ast.parse(independent)):
            if isinstance(node, ast.Import):
                imported.extend(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.append(node.module or "")
        self.assertFalse(any(name.startswith(("typeb", "src")) for name in imported))
        main = MODULE_PATH.read_text()
        ast.parse(main)
        for forbidden in ("numpy", "linalg", "lstsq", "scipy"):
            self.assertNotIn(forbidden, main)
            self.assertNotIn(forbidden, independent)

    def test_02_complete_catalog_bands_and_direct_record_formulas(self):
        self.assertEqual(len(self.m.BAND_RULES), 3473)
        seen = set()
        checked = 0
        for m in range(8, 16):
            self.assertEqual(len(self.m.catalog(m)), self.m.catalog_size(m))
            a = m - 6
            for b in range(1, a):
                for key in self.m.catalog(m):
                    pattern, independent = self.m.band_signature(key, a, b)
                    self.assertIn(pattern, self.m.BAND_RULES)
                    seen.add(pattern)
                    certificate = self.m.record_band_certificate(m, key, b)
                    normal = self.m.direct_normal_form(certificate["D"], certificate["j"], a, b)
                    self.assertEqual(certificate["source_x"], normal["UD"] + certificate["j"] + a + b)
                    self.assertEqual(certificate["actual_x"], normal["U3"])
                    self.assertEqual(certificate["source_offset"] - certificate["actual_offset"],
                                     certificate["depth_two_residual"] + certificate["third_cycle_residual"])
                    checked += 1
        self.assertEqual(checked, 290730)
        self.assertEqual(seen, set(self.m.BAND_RULES))
        for a in range(2, 15):
            m = a + 6
            for b in range(1, a):
                for t in range(6):
                    key = ((), (), t)
                    row = self.m.record_band_certificate(m, key, b)
                    self.assertEqual(row["source_offset"], t)
                    self.assertEqual(row["actual_offset"], t + a * (t - 5) - t * b)

    def test_03_strict_simplex_recursion_against_direct_sums(self):
        families = [(-1,), (-2,), (-3,), (-4,), (-5,), (-1, -1), (-2, -1),
                    (-1, -2), (-4, -1), (-1, -1, -1), (-2, -1, -1),
                    (-1, -1, -1, -1), (-1, -1, -1, -1, -1),
                    (-5, -4, -3, -2, -1)]
        for weights in families:
            terms = self.m.simplex_terms(weights)
            for N in range(7):
                direct = collections.Counter()
                for positions in itertools.combinations(range(1, N + 1), len(weights)):
                    direct[sum(weight * position for weight, position
                               in zip(weights, positions))] += 1
                for x in (2, 3, 5):
                    expected = sum(Fraction(coefficient) * Fraction(x) ** exponent
                                   for exponent, coefficient in direct.items())
                    self.assertEqual(evaluate_simplex(terms, N, x), expected,
                                     (weights, N, x))
        self.assertEqual(self.m.simplex_terms([]),
                         [({0: 1}, collections.Counter(), 0)])
        with self.assertRaises(self.m.VerificationError):
            self.m.simplex_terms((0,))
        with self.assertRaises(self.m.VerificationError):
            self.m.simplex_terms((1, -1))

    def test_04_trivariate_z_free_zero_and_exact_rational_record_link(self):
        symbolic = self.analysis["symbolic_transport_certificate"]
        self.assertEqual(symbolic["common_denominator_factors"],
                         [[-5, 1], [-4, 1], [-3, 1], [-2, 2], [-1, 5]])
        self.assertEqual((symbolic["source_rational_terms"],
                          symbolic["actual_rational_terms"]), (10521, 10521))
        self.assertEqual((symbolic["source_numerator_terms"],
                          symbolic["actual_numerator_terms"]), (90, 90))
        self.assertEqual(symbolic["source_minus_actual_xyz_coefficients"], [])
        self.assertEqual(symbolic["source_nonzero_z_xyz_coefficients"], [])
        self.assertEqual(symbolic["actual_nonzero_z_xyz_coefficients"], [])
        self.assertEqual(symbolic["source_z_exponents"], [0])
        self.assertEqual(symbolic["actual_z_exponents"], [0])
        self.assertEqual(symbolic["simplex_lengths"], {"N_X": "b-1", "N_Y": "a-b-1"})
        self.assertTrue(symbolic["arbitrary_a_b_identity_proved"])
        self.assertFalse(symbolic["finite_polynomial_fitting_used"])
        self.assertFalse(symbolic["solver_used"])
        source_terms = self.m.rational_terms("source")
        actual_terms = self.m.rational_terms("actual")
        denominator = self.m.common_denominator(source_terms, actual_terms)
        source = self.m.cleared_numerator(source_terms, denominator)
        actual = self.m.cleared_numerator(actual_terms, denominator)
        self.assertEqual(source, actual)
        common = symbolic["common_numerator_xyz_coefficients"]
        self.assertEqual(common, self.m.sparse_trivariate(source))
        denominator_poly = denominator_polynomial(denominator)
        for cell in self.analysis["coordinate_replay"]["cells"]:
            substituted = substitute_common_numerator(common, cell["a"], cell["b"])
            for side in ("source", "actual"):
                direct = offset_polynomial(cell, side)
                self.assertEqual(substituted,
                                 nonzero(self.m.polynomial_multiply(direct, denominator_poly)),
                                 (cell["m"], cell["b"], side))

    def test_05_coordinate_replay_boundaries_and_catalog_formula(self):
        cells = self.analysis["coordinate_replay"]["cells"]
        self.assertEqual(len(cells), 36)
        self.assertEqual(sum(cell["records"] for cell in cells), 290730)
        self.assertTrue(all(not cell["record_rows"] for cell in cells))
        for m in range(8, 16):
            group = [cell for cell in cells if cell["m"] == m]
            self.assertEqual(len(group), m - 7)
            expected = (m - 3) * (m + 3) * (m + 4) * (m + 5) * (m + 6) // 120
            self.assertEqual(self.m.catalog_size(m), expected)
            for cell in group:
                self.assertEqual(cell["source_x"], cell["actual_x"])
                self.assertEqual(cell["source_offsets"], cell["actual_offsets"])
                self.assertEqual(cell["source_minus_actual_x"], [])
                self.assertEqual(cell["source_offsets"], group[0]["source_offsets"])
                self.assertEqual(cell["actual_offsets"], group[0]["actual_offsets"])
                self.assertFalse(cell["record_permutation_constructed"])
        for m, b in ((8, 1), (9, 2), (13, 6), (15, 8)):
            fresh = self.m.cell_replay(m, b, include_records=True)
            saved = next(cell for cell in cells if cell["m"] == m and cell["b"] == b)
            self.assertEqual(len(fresh["record_rows"]), fresh["records"])
            self.assertEqual(fresh["records_sha256"], saved["records_sha256"])
            self.assertEqual({key: value for key, value in fresh.items() if key != "record_rows"},
                             {key: value for key, value in saved.items() if key != "record_rows"})
        self.assertEqual(self.m.band_location(0, 8, 2, 1), ("C", 0))
        self.assertEqual(self.m.band_location(0, 8, 2, 2), "X")
        self.assertEqual(self.m.band_location(1, 8, 2, 2), ("C", 0))
        self.assertEqual(self.m.band_location(2, 8, 2, 2), "Y")
        self.assertEqual(self.m.band_location(7, 8, 2, 2), ("A", -1))
        self.assertEqual(self.m.band_location(9, 8, 2, 2), ("S", 1))
        self.assertEqual(self.m.band_location(10, 8, 2, 2), ("B", 2))
        self.assertEqual(self.m.band_location(11, 8, 2, 2), ("R", 3))

    def test_06_rule_catalog_symbolic_scope_and_no_overclaim(self):
        catalog = self.analysis["band_rule_catalog"]
        self.assertEqual(catalog["rules"], 3473)
        self.assertEqual(catalog["excess_rules"],
                         {"0": 6, "1": 45, "2": 184, "3": 528, "4": 1124, "5": 1586})
        self.assertEqual(catalog["independent_dimension_rules"],
                         {"0": 1001, "1": 1274, "2": 819, "3": 308, "4": 65, "5": 6})
        self.assertEqual(len(catalog["rows"]), 3473)
        self.assertEqual(set(self.m.BAND_RULES), self.m.structural_band_patterns())
        rows = list(catalog["rows"])
        rows.sort(key=lambda row: row["band"])
        self.assertEqual(hashlib.sha256(self.m.canonical_bytes(rows)).hexdigest(),
                         catalog["rows_sha256"])
        scope = self.analysis["proof_scope"]
        self.assertIn("T3_(m,m-6,b)=V3_(m,m-6,b)", scope["proved"])
        self.assertIn("1<=b<m-6", scope["proved"])
        self.assertIn("N_X=b-1", scope["symbolic_transport"])
        for fragment in ("delta>=7", "arbitrary fixed inner pairs", "T_(m,3)=Q_(m,3)",
                         "record-level general-b permutation", "adjacent-b cycle basis"):
            self.assertIn(fragment, scope["not_proved"])
        self.assertEqual(self.analysis["symbolic_transport_certificate"],
                         self.m.symbolic_transport_certificate())

    def test_07_documentation_scope_and_four_end_outputs(self):
        raw = WITNESS_PATH.read_bytes()
        text = DOCUMENT_PATH.read_text()
        for fragment in ("276. Oblomkov 深度三", "引理276.1", "命题276.2",
                         "定理276.3", "推论276.4", "90 项", "10521", "290730",
                         "N_X=b-1", "没有构造记录级一般 b 置换", "不自动开始第271轮"):
            self.assertIn(fragment, text)
        for digest in (EXPECTED_WITNESS_SHA256, EXPECTED_MAIN_SHA256,
                       EXPECTED_INDEPENDENT_SHA256, sha256(Path(__file__))):
            self.assertIn(digest, text)
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_three_delta_six_general_b_band_transport"])
                else:
                    command.append(str(path))
                environment = dict(os.environ)
                environment["PYTHONDONTWRITEBYTECODE"] = "1"
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                else:
                    environment.pop("PYTHONPATH", None)
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, raw)

    def test_08_refuse_overwrite_detect_tampering_and_unique_witness(self):
        before = WITNESS_PATH.read_bytes()
        saved = json.loads(before)
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(saved)
            changed["round"] = 271
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-three-delta-six-general-b-band-transport*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_all_124_previous_core_files(self):
        expected = previous_core_hashes()
        self.assertEqual(len(expected), 124)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
