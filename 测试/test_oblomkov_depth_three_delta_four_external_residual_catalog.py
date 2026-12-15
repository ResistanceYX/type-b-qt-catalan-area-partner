from __future__ import annotations

import ast
import collections
import hashlib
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

from typeb.transport import oblomkov_depth_three_delta_four_external_residual_catalog as catalog
from typeb.transport import oblomkov_depth_three_inner_pair_cycle_interface as interface
from typeb.transport.oblomkov_depth_one_component_triangle import (
    components, dyck_words, statistics,
)
from test_oblomkov_depth_three_delta_three_explicit_transport import (
    previous_core_hashes as round265_previous_core_hashes,
)

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_three_delta_four_external_residual_catalog.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度三delta四外部残差目录验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-three-delta-four-external-residual-catalog.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度三delta四外部残差目录.md"
EXPECTED_WITNESS_SHA256 = "c1d95715c82675c9b8451f77762cad8bfb358d744fdde358229a9ed1dbae9311"
EXPECTED_MAIN_SHA256 = "3de3db64142e1669bf53050539a9a504cdc3bd1d0c5bd58cba51bfbcaa9f4173"
EXPECTED_INDEPENDENT_SHA256 = "a62a28a97ccee98d9545f90434c446a52c6789a21edf6cb9e09ca4a6076a2082"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def previous_core_hashes() -> dict[str, str]:
    expected = round265_previous_core_hashes()
    if len(expected) != 104:
        raise AssertionError(len(expected))
    expected.update({
        "src/typeb/transport/oblomkov_depth_three_delta_three_explicit_transport.py":
            "9b7645bd90151ea242f9657f176d941397103bf5f732b1c6999e103e0d263cd6",
        "测试/只读Oblomkov深度三delta三显式运输验证.py":
            "ce2def89e39fe1f1a4e2e40bc14f6afdd05cdc8271dd2627fba4e002b73ee191",
        "测试/test_oblomkov_depth_three_delta_three_explicit_transport.py":
            "f6139d9d6e3c66306d243279b860670c3826f6934f2e6681ad428077d2cb6847",
        "见证/运输/oblomkov-depth-three-delta-three-explicit-transport.json":
            "f4e76ed894c89e9c088f3c6cf698489df89f04b57666db7a920a99d82a722617",
    })
    return expected


class DepthThreeDeltaFourExternalResidualCatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = catalog
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        self.assertEqual(len(self.raw), 7415797)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (266, 272))
        summary = self.saved["summary"]
        self.assertEqual((summary["coordinate_cells"], summary["coordinate_records"]), (28, 8134))
        self.assertEqual(summary["finite_zero_defect_cells"], 28)
        self.assertEqual((summary["source_cells_checked"], summary["source_records_checked"]),
                         (15, 2954))
        self.assertEqual(summary["catalog_D_j_pairs_checked"], 1610)
        self.assertEqual(summary["general_external_records_checked"], 13378)
        for key in ("delta_four_catalog_all_orders_proved",
                    "delta_four_source_offsets_all_orders_proved",
                    "seven_segment_external_residuals_all_orders_proved",
                    "delta_four_external_residual_interface_all_orders_proved",
                    "per_excess_only_transport_obstruction_all_orders_proved",
                    "nonadditive_A_boundary_family_all_orders_proved",
                    "finite_checks_are_not_arbitrary_order_proof"):
            self.assertTrue(summary[key])
        for key in ("delta_four_source_actual_transport_all_orders_proved",
                    "delta_four_Laurent_closed_form_proved",
                    "delta_four_base_permutation_constructed",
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

    def test_02_source_direct_bounded_G_and_catalog(self):
        cells = records = 0
        for m in range(6, 11):
            a = m - 4
            for b in range(1, a):
                direct = collections.Counter()
                for word in dyck_words(m):
                    UD = statistics(word)["U"]
                    for j in range(a + 1, components(word) + 1):
                        direct[UD + j + a + b] += 1
                self.assertEqual(direct, self.m.source_polynomial(m, b), (m, b, "catalog"))
                self.assertEqual(direct, self.m.bounded_excess_source(m, 4, b),
                                 (m, b, "bounded"))
                self.assertEqual(direct, self.m.inner_pair_source_closed_form(m, a, b),
                                 (m, b, "G"))
                cells += 1
                records += sum(direct.values())
        self.assertEqual((cells, records), (15, 2954))
        replay = self.saved["source_replay"]
        self.assertEqual((replay["cells"], replay["records"]), (15, 2954))
        for row in replay["rows"]:
            self.assertEqual(row["source_direct_x"], row["bounded_excess_x"])
            self.assertEqual(row["source_direct_x"], row["G_closed_x"])
            self.assertEqual(row["source_direct_x"], row["catalog_source_x"])
            self.assertEqual(row["direct_minus_catalog_x"], [])

    def test_03_delta_four_catalog_exact_coverage_and_counts(self):
        checked = 0
        for m in range(6, 13):
            a = m - 4
            direct = {(word, j) for word in dyck_words(m)
                      for j in range(a + 1, components(word) + 1)}
            represented = {self.m.record_word(key, m): key for key in self.m.catalog(m)}
            self.assertEqual(len(represented), len(self.m.catalog(m)))
            self.assertEqual(set(represented), direct, (m, a))
            for (word, j), key in represented.items():
                self.assertLessEqual(m - components(word), 3)
                self.assertEqual(j - a - 1 - self.m.ell_defect(word),
                                 self.m.source_offset(key, m), (m, key))
            self.assertEqual(len(direct), self.m.catalog_size(m))
            self.assertEqual(sum(self.m.excess_counts(m)), len(direct))
            checked += len(direct)
        self.assertEqual(checked, 1610)
        self.assertEqual(self.saved["catalog_coverage"]["legal_D_j_pairs"], 1610)
        for row in self.saved["catalog_coverage"]["rows"]:
            self.assertTrue(row["exact_coverage"])
            self.assertEqual(row["legal_D_j_pairs"], row["catalog_D_j_pairs"])

    def test_04_general_external_formula_and_generic_normal_form(self):
        general = self.saved["general_external_coordinate_replay"]
        self.assertEqual(general["records"], 13378)
        self.assertEqual(general, self.m.general_external_replay())
        checked = 0
        for m in range(6, 9):
            a = m - 4
            for b in range(1, a):
                for key in self.m.catalog(m):
                    word, j = self.m.record_word(key, m)
                    direct = self.m.direct_normal_form(word, j, a, b)
                    generic = interface.depth_three_normal_form(word, j, a, b)
                    self.assertEqual(direct["UD"], generic["U_D"])
                    self.assertEqual(direct["U2"], generic["U2"])
                    self.assertEqual(direct["U3"], generic["U3"])
                    self.assertEqual(direct["z2"], generic["z2"])
                    self.assertEqual(direct["z3"], generic["z3"])
                    self.assertEqual(direct["residual"], generic["residual"])
                    certificate = self.m.record_certificate(m, key, b)
                    self.assertEqual(certificate["source_minus_actual"],
                                     certificate["depth_two_residual"] +
                                     certificate["third_cycle_residual"])
                    checked += 1
        self.assertEqual(checked, 757)

    def test_05_all_cells_coordinate_interface_and_finite_regression(self):
        cells = self.saved["coordinate_replay"]["cells"]
        self.assertEqual(len(cells), 28)
        record_total = 0
        for cell in cells:
            m, b = cell["m"], cell["b"]
            self.assertEqual(cell, self.m.cell_replay(m, b, include_records=True))
            self.assertEqual(cell["source_x"], cell["depth_two_shifted_x"])
            self.assertEqual(cell["actual_x"], cell["coordinate_actual_x"])
            self.assertEqual(cell["source_minus_depth_two_shifted_x"], [])
            self.assertEqual(cell["source_minus_actual_x"], [])
            self.assertEqual(cell["external_residual_interface_x"], [])
            self.assertTrue(cell["finite_zero_defect_regression"])
            self.assertFalse(cell["source_actual_equality_proved_by_this_cell"])
            self.assertFalse(cell["record_permutation_constructed"])
            self.assertEqual(cell["records"], len(cell["record_rows"]))
            for name in ("depth_two_residual_histogram", "third_cycle_residual_histogram",
                         "normalized_depth_two_residual_histogram",
                         "normalized_third_cycle_residual_histogram"):
                self.assertEqual(sum(value for _, value in cell[name]), cell["records"])
            record_total += cell["records"]
        self.assertEqual(record_total, 8134)

    def test_06_star_layer_and_A_boundary_obstructions(self):
        for m in range(6, 13):
            a = m - 4
            for b in range(1, a):
                for t in range(4):
                    certificate = self.m.record_certificate(m, ("S", t), b)
                    self.assertEqual(certificate["source_offset"], t)
                    self.assertEqual(certificate["actual_offset"], (a + 1 - b) * t - 3 * a)
                self.assertEqual(self.m.record_certificate(m, ("S", 0), b)["actual_offset"], -3 * a)
        boundary = self.saved["boundary_analysis"]
        self.assertFalse(boundary["star_layer_obstruction"]["per_excess_only_transport_possible"])
        self.assertFalse(boundary["A_boundary_nonadditive_family"]["additive_block_weights_suffice"])
        rows = boundary["A_boundary_nonadditive_family"]["records"]
        self.assertEqual(len(rows), 11)
        for row in rows:
            a = row["a"]
            certificate = self.m.record_certificate(a + 4, ("WW", 0, a - 1, 0), 1)
            self.assertEqual(certificate["normalized_depth_two_residual"], -2)
            self.assertEqual(certificate["normalized_third_cycle_residual"], 1)
            self.assertEqual(row["single_double_additive_prediction_r3"], 0)
        self.assertFalse(boundary["delta_four_base_permutation_constructed"])
        self.assertFalse(boundary["delta_four_adjacent_b_cycle_basis_constructed"])
        self.assertTrue(boundary["returned_to_general_two_stage_external_residual_interface"])

    def test_07_examples_documentation_scope_and_four_end_outputs(self):
        examples = self.saved["explicit_examples"]
        smallest = examples["smallest_delta_four_cell"]
        self.assertEqual(smallest["records"], 75)
        self.assertEqual(len(smallest["record_rows"]), 75)
        self.assertEqual(examples["A_boundary_record_m_eight"]["normalized_third_cycle_residual"], 1)
        text = DOCUMENT_PATH.read_text()
        for fragment in ("272. Oblomkov 深度三", "引理272.1", "命题272.2",
                         "定理272.3", "推论272.4", "命题272.5",
                         "没有证明 \\(\\delta=4\\) 的任意阶源—实际运输", "不自动开始第267轮"):
            self.assertIn(fragment, text)
        for digest in (EXPECTED_WITNESS_SHA256, EXPECTED_MAIN_SHA256,
                       EXPECTED_INDEPENDENT_SHA256, sha256(Path(__file__))):
            self.assertIn(digest, text)
        scope = self.saved["proof_scope"]
        self.assertIn("delta=4 source-actual transport", scope["not_proved"])
        self.assertIn("T_(m,3)=Q_(m,3)", scope["not_proved"])
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_three_delta_four_external_residual_catalog"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                    environment["PYTHONDONTWRITEBYTECODE"] = "1"
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_08_refuse_overwrite_detect_tampering_and_unique_witness(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 267
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-three-delta-four-external-residual-catalog*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_all_108_previous_core_files(self):
        expected = previous_core_hashes()
        self.assertEqual(len(expected), 108)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
