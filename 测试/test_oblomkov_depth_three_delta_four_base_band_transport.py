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
sys.path.insert(0, str(ROOT / "测试"))

from typeb.transport import oblomkov_depth_three_delta_four_base_band_transport as band
from test_oblomkov_depth_three_delta_four_external_residual_catalog import (
    previous_core_hashes as round266_previous_core_hashes,
)

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_three_delta_four_base_band_transport.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度三delta四基例分带运输验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-three-delta-four-base-band-transport.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度三delta四基例分带运输.md"
EXPECTED_WITNESS_SHA256 = "ba9f76195e62e6c0f33d1058314ed88b032614ea6618307e797547eed5e77665"
EXPECTED_MAIN_SHA256 = "9f8c1154244c4d75d038c91a16a2db215f3e62ccc6aed92fd70ded23e4a40707"
EXPECTED_INDEPENDENT_SHA256 = "60f2e915872df95343c398c38d79d43309b2f3ccbdab65bcfe024fc37cb8964c"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def previous_core_hashes() -> dict[str, str]:
    expected = round266_previous_core_hashes()
    if len(expected) != 108:
        raise AssertionError(len(expected))
    expected.update({
        "src/typeb/transport/oblomkov_depth_three_delta_four_external_residual_catalog.py":
            "3de3db64142e1669bf53050539a9a504cdc3bd1d0c5bd58cba51bfbcaa9f4173",
        "测试/只读Oblomkov深度三delta四外部残差目录验证.py":
            "a62a28a97ccee98d9545f90434c446a52c6789a21edf6cb9e09ca4a6076a2082",
        "测试/test_oblomkov_depth_three_delta_four_external_residual_catalog.py":
            "d3507a6e1153bf7d5bcc655dc8b6c53b47a8480c6937cd0a1399868de8273a59",
        "见证/运输/oblomkov-depth-three-delta-four-external-residual-catalog.json":
            "c1d95715c82675c9b8451f77762cad8bfb358d744fdde358229a9ed1dbae9311",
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


def substitute_common_numerator(rows: list[list[int]], a: int) -> dict[int, int]:
    answer = collections.Counter()
    for exponent_x, exponent_y, coefficient in rows:
        answer[exponent_x + a * exponent_y] += coefficient
    return nonzero(answer)


def direct_offset_polynomial(cell: dict, side: str) -> dict[int, int]:
    name = "source_offset" if side == "source" else "actual_b_one_offset"
    answer = collections.Counter(row[name] for row in cell["record_rows"])
    return nonzero(answer)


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


class DepthThreeDeltaFourBaseBandTransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = band
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        raw = WITNESS_PATH.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(len(raw), 4275341)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(raw, self.m.canonical_bytes(saved))
        self.assertEqual(saved, self.analysis)
        self.assertEqual((saved["round"], saved["documentation_section"]), (267, 273))
        summary = saved["summary"]
        self.assertEqual((summary["band_rules"], summary["nonstar_actual_band_rules"]),
                         (120, 116))
        self.assertEqual((summary["coordinate_cells"], summary["coordinate_records"]),
                         (13, 6994))
        self.assertEqual((summary["symbolic_common_numerator_terms"],
                          summary["symbolic_difference_terms"]), (18, 0))
        for key in ("delta_four_base_band_formulas_all_orders_proved",
                    "delta_four_b_one_transport_all_orders_proved",
                    "finite_checks_are_not_arbitrary_order_proof",
                    "arbitrary_order_proof_is_symbolic_identity"):
            self.assertTrue(summary[key])
        for key in ("delta_four_base_record_permutation_constructed",
                    "delta_four_short_common_Laurent_closed_form_proved",
                    "delta_four_arbitrary_b_transport_all_orders_proved",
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
        ast.parse(MODULE_PATH.read_text())

    def test_02_complete_bands_and_direct_record_formulas(self):
        rules = self.m.all_band_rules()
        self.assertEqual(len(rules), 120)
        self.assertEqual(len(self.m.ACTUAL_BAND_RULES), 116)
        checked = 0
        for m in range(6, 19):
            a = m - 4
            for key in self.m.base.catalog(m):
                pattern, independent = self.m.band_signature(key, a)
                self.assertIn(pattern, rules)
                certificate = self.m.record_band_certificate(m, key)
                direct = self.m.base.record_certificate(m, key, 1)
                self.assertEqual(certificate["source_offset"], direct["source_offset"])
                self.assertEqual(certificate["actual_b_one_offset"], direct["actual_offset"])
                self.assertEqual(certificate["source_offset"] - certificate["actual_b_one_offset"],
                                 direct["depth_two_residual"] + direct["third_cycle_residual"])
                checked += 1
        self.assertEqual(checked, 6994)
        split = ("M", 1, 0, ("Y", "Y"))
        self.assertEqual(rules[(split[0], 1, 0, split[3], "<")][1],
                         (-1, -1, -1, -1))
        self.assertEqual(rules[(split[0], 1, 0, split[3], ">")][1],
                         (-2, -1, -1, -1))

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

    def test_04_bivariate_zero_and_exact_rational_record_link(self):
        symbolic = self.analysis["symbolic_transport_certificate"]
        self.assertEqual(symbolic["common_denominator_factors"],
                         [[-3, 1], [-2, 1], [-1, 3]])
        self.assertEqual((symbolic["source_rational_terms"],
                          symbolic["actual_rational_terms"]), (189, 189))
        self.assertEqual((symbolic["source_numerator_terms"],
                          symbolic["actual_numerator_terms"]), (18, 18))
        self.assertEqual(symbolic["source_minus_actual_xy_coefficients"], [])
        self.assertTrue(symbolic["arbitrary_a_identity_proved"])
        self.assertFalse(symbolic["finite_polynomial_fitting_used"])
        self.assertFalse(symbolic["solver_used"])
        source_terms = self.m.rational_terms("source")
        actual_terms = self.m.rational_terms("actual")
        denominator = self.m.common_denominator(source_terms, actual_terms)
        source = self.m.cleared_numerator(source_terms, denominator)
        actual = self.m.cleared_numerator(actual_terms, denominator)
        self.assertEqual(source, actual)
        common = symbolic["common_numerator_xy_coefficients"]
        self.assertEqual(common, self.m.sparse_bivariate(source))
        denominator_poly = denominator_polynomial(denominator)
        for cell in self.analysis["coordinate_replay"]["cells"]:
            a = cell["a"]
            substituted = substitute_common_numerator(common, a)
            for side in ("source", "actual"):
                direct = direct_offset_polynomial(cell, side)
                self.assertEqual(substituted,
                                 nonzero(self.m.polynomial_multiply(direct, denominator_poly)),
                                 (cell["m"], side))

    def test_05_coordinate_replay_boundaries_and_C_regression(self):
        cells = self.analysis["coordinate_replay"]["cells"]
        self.assertEqual(len(cells), 13)
        self.assertEqual(sum(cell["records"] for cell in cells), 6994)
        for cell in cells:
            m = cell["m"]
            self.assertEqual(cell, self.m.cell_replay(m, include_records=True))
            self.assertEqual(cell["source_x"], cell["actual_b_one_x"])
            self.assertEqual(cell["source_minus_actual_x"], [])
            self.assertEqual(cell["records"], len(cell["record_rows"]))
            self.assertFalse(cell["record_permutation_constructed"])
            self.assertTrue(cell["base_transport_proved_for_all_a_by_symbolic_certificate"])
        pattern, independent = self.m.band_signature(("W", 0, 0), 2)
        self.assertEqual(pattern, ("W", None, 0, (("C", 0),), None))
        self.assertEqual(independent, ())
        self.assertEqual(self.m.source_band_coefficients(pattern), (-1, 0))
        self.assertEqual(self.m.record_band_certificate(6, ("W", 0, 0))["source_offset"], -1)
        for a in range(2, 15):
            m = a + 4
            star = self.m.record_band_certificate(m, ("S", 0))
            self.assertEqual((star["source_offset"], star["actual_b_one_offset"]), (0, -3 * a))
            boundary = self.m.base.record_certificate(m, ("WW", 0, a - 1, 0), 1)
            self.assertEqual(boundary["normalized_depth_two_residual"], -2)
            self.assertEqual(boundary["normalized_third_cycle_residual"], 1)
            self.assertNotEqual(boundary["source_offset"], boundary["actual_offset"])
        layers = {t: (collections.Counter(), collections.Counter()) for t in range(4)}
        for row in cells[0]["record_rows"]:
            layers[row["t"]][0][row["source_x"]] += 1
            layers[row["t"]][1][row["actual_x"]] += 1
        for source, actual in layers.values():
            self.assertTrue(self.m.difference(source, actual))

    def test_06_rule_catalog_symbolic_scope_and_no_overclaim(self):
        catalog = self.analysis["band_rule_catalog"]
        self.assertEqual((catalog["rules"], catalog["nonstar_actual_rules"]), (120, 116))
        self.assertEqual(len(catalog["rows"]), 120)
        rows = list(catalog["rows"])
        rows.sort(key=lambda row: row["band"])
        self.assertEqual(hashlib.sha256(self.m.canonical_bytes(rows)).hexdigest(),
                         catalog["rows_sha256"])
        self.assertEqual(sum(row["independent_dimensions"] == 0 for row in rows), 75)
        scope = self.analysis["proof_scope"]
        self.assertIn("T3_(m,m-4,1)=V3_(m,m-4,1)", scope["proved"])
        self.assertIn("every m>=6", scope["proved"])
        for fragment in ("arbitrary b", "record-level base permutation",
                         "short common Laurent closed form", "T_(m,3)=Q_(m,3)"):
            self.assertIn(fragment, scope["not_proved"])
        self.assertEqual(self.analysis["symbolic_transport_certificate"],
                         self.m.symbolic_transport_certificate())

    def test_07_documentation_scope_and_four_end_outputs(self):
        raw = WITNESS_PATH.read_bytes()
        text = DOCUMENT_PATH.read_text()
        for fragment in ("273. Oblomkov 深度三", "引理273.1", "命题273.2",
                         "定理273.3", "推论273.4", "18 项", "6994",
                         "没有构造记录级基例置换", "不自动开始第268轮"):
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_three_delta_four_base_band_transport"])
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
            changed["round"] = 268
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-three-delta-four-base-band-transport*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_all_112_previous_core_files(self):
        expected = previous_core_hashes()
        self.assertEqual(len(expected), 112)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
