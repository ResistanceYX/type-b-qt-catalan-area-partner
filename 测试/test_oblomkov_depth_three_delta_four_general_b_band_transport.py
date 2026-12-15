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

from typeb.transport import oblomkov_depth_three_delta_four_base_band_transport as base_band
from typeb.transport import oblomkov_depth_three_delta_four_general_b_band_transport as band
from test_oblomkov_depth_three_delta_four_base_band_transport import (
    previous_core_hashes as round267_previous_core_hashes,
)

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_three_delta_four_general_b_band_transport.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度三delta四一般b分带运输验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-three-delta-four-general-b-band-transport.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度三delta四一般b分带运输.md"
EXPECTED_WITNESS_SHA256 = "54ee8712f1ff60969433e78825e86a9417d24ee5dbf552a8372a0d05edce5ecc"
EXPECTED_MAIN_SHA256 = "f58139b98b75a672a823bd006c7ad3dd2465f0cf11c28628a03cff7d4d8c81a8"
EXPECTED_INDEPENDENT_SHA256 = "d8ae95497d50d880bfd30e62725a7b64e40289a558419819d4a1fef1b1d0b13a"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def previous_core_hashes() -> dict[str, str]:
    expected = round267_previous_core_hashes()
    if len(expected) != 112:
        raise AssertionError(len(expected))
    expected.update({
        "src/typeb/transport/oblomkov_depth_three_delta_four_base_band_transport.py":
            "9f8c1154244c4d75d038c91a16a2db215f3e62ccc6aed92fd70ded23e4a40707",
        "测试/只读Oblomkov深度三delta四基例分带运输验证.py":
            "60f2e915872df95343c398c38d79d43309b2f3ccbdab65bcfe024fc37cb8964c",
        "测试/test_oblomkov_depth_three_delta_four_base_band_transport.py":
            "168f4d2fa6bc45c6b3d6c588f930ad1f0694e03318a72cb596f251f45cc5e024",
        "见证/运输/oblomkov-depth-three-delta-four-base-band-transport.json":
            "ba9f76195e62e6c0f33d1058314ed88b032614ea6618307e797547eed5e77665",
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


class DepthThreeDeltaFourGeneralBBandTransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = band
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        raw = WITNESS_PATH.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(len(raw), 946519)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(raw, self.m.canonical_bytes(saved))
        self.assertEqual(saved, self.analysis)
        self.assertEqual((saved["round"], saved["documentation_section"]), (268, 274))
        summary = saved["summary"]
        self.assertEqual((summary["band_rules"], summary["nonstar_actual_band_rules"]),
                         (176, 172))
        self.assertEqual((summary["coordinate_cells"], summary["coordinate_records"]),
                         (91, 67340))
        self.assertEqual((summary["symbolic_rational_terms_per_side"],
                          summary["symbolic_common_numerator_terms"]), (355, 18))
        self.assertEqual((summary["symbolic_difference_terms"],
                          summary["symbolic_nonzero_z_terms"]), (0, 0))
        for key in ("delta_four_base_band_formulas_all_orders_proved",
                    "delta_four_general_band_formulas_all_orders_proved",
                    "delta_four_b_one_transport_all_orders_proved",
                    "delta_four_arbitrary_b_transport_all_orders_proved",
                    "delta_four_actual_b_independence_all_orders_proved",
                    "delta_four_adjacent_b_shift_all_orders_proved",
                    "delta_four_short_common_Laurent_closed_form_proved",
                    "finite_checks_are_not_arbitrary_order_proof",
                    "arbitrary_order_proof_is_symbolic_identity"):
            self.assertTrue(summary[key])
        for key in ("delta_four_base_record_permutation_constructed",
                    "delta_four_general_record_permutation_constructed",
                    "delta_four_adjacent_b_cycle_basis_constructed",
                    "extreme_delta_four_or_higher_transport_all_orders_proved",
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

    def test_02_complete_bands_and_direct_record_formulas(self):
        rules = self.m.all_band_rules()
        self.assertEqual(len(rules), 176)
        self.assertEqual(len(self.m.ACTUAL_BAND_RULES), 172)
        seen = set()
        checked = 0
        for m in range(6, 19):
            a = m - 4
            for b in range(1, a):
                for key in self.m.base.catalog(m):
                    pattern, independent = self.m.band_signature(key, a, b)
                    self.assertIn(pattern, rules)
                    seen.add(pattern)
                    certificate = self.m.record_band_certificate(m, key, b)
                    direct = self.m.base.record_certificate(m, key, b)
                    self.assertEqual(certificate["source_offset"], direct["source_offset"])
                    self.assertEqual(certificate["actual_offset"], direct["actual_offset"])
                    self.assertEqual(certificate["source_offset"] - certificate["actual_offset"],
                                     direct["depth_two_residual"] + direct["third_cycle_residual"])
                    checked += 1
        self.assertEqual(checked, 67340)
        self.assertEqual(seen, set(rules))
        split = ("M", 1, 0, ("X", "X"), ">")
        self.assertEqual(rules[split][1], (2, -1, 0, -1, -1))
        for a in range(2, 15):
            m = a + 4
            for b in range(1, a):
                for t in range(4):
                    row = self.m.record_band_certificate(m, ("S", t), b)
                    self.assertEqual(row["source_offset"], t)
                    self.assertEqual(row["actual_offset"], t + a * (t - 3) - t * b)

    def test_03_strict_simplex_recursion_against_direct_sums(self):
        families = [(-1,), (-2,), (-3,), (-1, -1), (-2, -1),
                    (-1, -2), (-1, -1, -1), (-2, -1, -1)]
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
                         [[-3, 1], [-2, 1], [-1, 3]])
        self.assertEqual((symbolic["source_rational_terms"],
                          symbolic["actual_rational_terms"]), (355, 355))
        self.assertEqual((symbolic["source_numerator_terms"],
                          symbolic["actual_numerator_terms"]), (18, 18))
        self.assertEqual(symbolic["source_minus_actual_xyz_coefficients"], [])
        self.assertEqual(symbolic["source_nonzero_z_xyz_coefficients"], [])
        self.assertEqual(symbolic["actual_nonzero_z_xyz_coefficients"], [])
        self.assertEqual(symbolic["source_z_exponents"], [0])
        self.assertEqual(symbolic["actual_z_exponents"], [0])
        self.assertEqual(symbolic["simplex_lengths"], {"N_X": "b-1", "N_Y": "a-b-1"})
        self.assertTrue(symbolic["arbitrary_a_b_identity_proved"])
        self.assertTrue(symbolic["base_numerator_xy_match"])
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
        self.assertEqual(symbolic["common_numerator_xy_coefficients"],
                         base_band.symbolic_transport_certificate()["common_numerator_xy_coefficients"])
        denominator_poly = denominator_polynomial(denominator)
        for cell in self.analysis["coordinate_replay"]["cells"]:
            substituted = substitute_common_numerator(common, cell["a"], cell["b"])
            for side in ("source", "actual"):
                direct = offset_polynomial(cell, side)
                self.assertEqual(substituted,
                                 nonzero(self.m.polynomial_multiply(direct, denominator_poly)),
                                 (cell["m"], cell["b"], side))

    def test_05_coordinate_replay_boundaries_and_base_reduction(self):
        cells = self.analysis["coordinate_replay"]["cells"]
        self.assertEqual(len(cells), 91)
        self.assertEqual(sum(cell["records"] for cell in cells), 67340)
        self.assertTrue(all(not cell["record_rows"] for cell in cells))
        for m in range(6, 19):
            group = [cell for cell in cells if cell["m"] == m]
            self.assertEqual(len(group), m - 5)
            for cell in group:
                self.assertEqual(cell["source_x"], cell["actual_x"])
                self.assertEqual(cell["source_offsets"], cell["actual_offsets"])
                self.assertEqual(cell["source_minus_actual_x"], [])
                self.assertEqual(cell["source_offsets"], group[0]["source_offsets"])
                self.assertEqual(cell["actual_offsets"], group[0]["actual_offsets"])
                self.assertFalse(cell["record_permutation_constructed"])
        for m, b in ((6, 1), (7, 2), (13, 8), (18, 13)):
            fresh = self.m.cell_replay(m, b, include_records=True)
            saved = next(cell for cell in cells if cell["m"] == m and cell["b"] == b)
            self.assertEqual(len(fresh["record_rows"]), fresh["records"])
            self.assertEqual(fresh["records_sha256"], saved["records_sha256"])
            self.assertEqual({key: value for key, value in fresh.items() if key != "record_rows"},
                             {key: value for key, value in saved.items() if key != "record_rows"})
        seen = set()
        for m in range(6, 19):
            a = m - 4
            for key in self.m.base.catalog(m):
                pattern, _ = self.m.band_signature(key, a, 1)
                seen.add(pattern)
                for side in ("source", "actual"):
                    coefficients = self.m.band_coefficients(pattern, side)
                    reduced = (coefficients[0] + coefficients[2], coefficients[1],
                               *coefficients[3:])
                    self.assertEqual(reduced, base_band.band_coefficients(pattern, side),
                                     (m, key, pattern, side))
        self.assertEqual(len(seen), 120)
        pattern, independent = self.m.band_signature(("M", 1, 1, 0), 8, 5)
        self.assertEqual(pattern, ("M", 1, 0, ("X", "X"), ">"))
        self.assertEqual(independent, (1, 0))
        source = self.m.record_band_certificate(9, ("W", 2, 0), 3)
        self.assertEqual(source["source_offset"], -3)

    def test_06_rule_catalog_symbolic_scope_and_no_overclaim(self):
        catalog = self.analysis["band_rule_catalog"]
        self.assertEqual((catalog["rules"], catalog["nonstar_actual_rules"]), (176, 172))
        self.assertEqual(catalog["family_rules"],
                         {"A": 24, "M": 48, "P": 25, "S": 4,
                          "W": 21, "WW": 34, "WWW": 20})
        self.assertEqual(len(catalog["rows"]), 176)
        rows = list(catalog["rows"])
        rows.sort(key=lambda row: row["band"])
        self.assertEqual(hashlib.sha256(self.m.canonical_bytes(rows)).hexdigest(),
                         catalog["rows_sha256"])
        scope = self.analysis["proof_scope"]
        self.assertIn("T3_(m,m-4,b)=V3_(m,m-4,b)", scope["proved"])
        self.assertIn("1<=b<m-4", scope["proved"])
        self.assertIn("N_X=b-1", scope["symbolic_transport"])
        for fragment in ("delta>=5", "arbitrary fixed inner pairs", "T_(m,3)=Q_(m,3)",
                         "record-level general-b permutation", "adjacent-b cycle basis"):
            self.assertIn(fragment, scope["not_proved"])
        self.assertEqual(self.analysis["symbolic_transport_certificate"],
                         self.m.symbolic_transport_certificate())

    def test_07_documentation_scope_and_four_end_outputs(self):
        raw = WITNESS_PATH.read_bytes()
        text = DOCUMENT_PATH.read_text()
        for fragment in ("274. Oblomkov 深度三", "引理274.1", "命题274.2",
                         "定理274.3", "推论274.4", "18 项", "355", "67340",
                         "N_X=b-1", "没有构造记录级一般 b 置换", "不自动开始第269轮"):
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_three_delta_four_general_b_band_transport"])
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
            changed["round"] = 269
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-three-delta-four-general-b-band-transport*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_all_116_previous_core_files(self):
        expected = previous_core_hashes()
        self.assertEqual(len(expected), 116)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
