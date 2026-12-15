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

from typeb.transport import oblomkov_depth_three_delta_three_explicit_transport as transport
from typeb.transport import oblomkov_depth_three_inner_pair_cycle_interface as interface
from typeb.transport.oblomkov_depth_one_component_triangle import (
    components, dyck_words, statistics,
)
from test_oblomkov_depth_three_extreme_inner_defect_slices import (
    previous_core_hashes as round264_previous_core_hashes,
)

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_three_delta_three_explicit_transport.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度三delta三显式运输验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-three-delta-three-explicit-transport.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度三delta三显式运输.md"
EXPECTED_WITNESS_SHA256 = "f4e76ed894c89e9c088f3c6cf698489df89f04b57666db7a920a99d82a722617"
EXPECTED_MAIN_SHA256 = "9b7645bd90151ea242f9657f176d941397103bf5f732b1c6999e103e0d263cd6"
EXPECTED_INDEPENDENT_SHA256 = "ce2def89e39fe1f1a4e2e40bc14f6afdd05cdc8271dd2627fba4e002b73ee191"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def previous_core_hashes() -> dict[str, str]:
    expected = round264_previous_core_hashes()
    if len(expected) != 100:
        raise AssertionError(len(expected))
    expected.update({
        "src/typeb/transport/oblomkov_depth_three_extreme_inner_defect_slices.py":
            "952768bf233b460832c848202752d82fda9c72cfd36d526126b6e35183168fce",
        "测试/只读Oblomkov深度三极值内层切片验证.py":
            "cef96249485e3b67dc5d970d9de92ee214064630207848348f7040961ed7a00a",
        "测试/test_oblomkov_depth_three_extreme_inner_defect_slices.py":
            "0790d4c609a73cec99a0ac6f007ff1eb9f19d4384d602b89420962dcfd7c0b2f",
        "见证/运输/oblomkov-depth-three-extreme-inner-defect-slices.json":
            "004db69fbf84141d19b1e947672545582043f08d8f237fe5f532ce724b88ee07",
    })
    return expected


class DepthThreeDeltaThreeExplicitTransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = transport
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        self.assertEqual(len(self.raw), 8409055)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (265, 271))
        summary = self.saved["summary"]
        self.assertEqual((summary["transport_cells"], summary["transport_records"]), (496, 187240))
        self.assertEqual((summary["base_orders"], summary["base_records"]), (31, 8370))
        self.assertEqual((summary["step_rows"], summary["step_records"]), (465, 178870))
        self.assertEqual(summary["source_cells_checked"], 21)
        self.assertEqual(summary["source_records_checked"], 1015)
        self.assertEqual(summary["catalog_D_j_pairs_checked"], 412)
        self.assertEqual(summary["direct_coordinate_records_checked"], 1015)
        for key in ("delta_three_catalog_all_orders_proved",
                    "delta_three_source_actual_transport_all_orders_proved",
                    "delta_three_explicit_record_permutation_all_orders_proved",
                    "delta_three_residual_table_all_orders_proved",
                    "extreme_delta_one_through_three_transport_all_orders_proved",
                    "finite_checks_are_not_arbitrary_order_proof"):
            self.assertTrue(summary[key])
        for key in ("extreme_delta_four_or_higher_transport_all_orders_proved",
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

    def test_02_source_direct_bounded_G_and_triangular_closed_form(self):
        cells = records = 0
        for m in range(5, 11):
            a = m - 3
            for b in range(1, a):
                direct = collections.Counter()
                for D in dyck_words(m):
                    UD = statistics(D)["U"]
                    for j in range(a + 1, components(D) + 1):
                        direct[UD + j + a + b] += 1
                closed = self.m.delta_three_closed_form(m, b)
                self.assertEqual(direct, self.m.source_polynomial(m, b), (m, b, "catalog"))
                self.assertEqual(direct, self.m.bounded_excess_source(m, 3, b), (m, b, "bounded"))
                self.assertEqual(direct, self.m.inner_pair_source_closed_form(m, a, b), (m, b, "G"))
                self.assertEqual(direct, closed, (m, b, "triangular"))
                cells += 1
                records += sum(direct.values())
        self.assertEqual((cells, records), (21, 1015))
        replay = self.saved["source_replay"]
        self.assertEqual((replay["cells"], replay["records"]), (21, 1015))
        for row in replay["rows"]:
            self.assertEqual(row["source_direct_x"], row["bounded_excess_x"])
            self.assertEqual(row["source_direct_x"], row["G_closed_x"])
            self.assertEqual(row["source_direct_x"], row["triangular_closed_x"])
            self.assertEqual(row["direct_minus_closed_x"], [])

    def test_03_delta_three_catalog_exact_coverage_and_source_coordinates(self):
        checked = 0
        for m in range(5, 13):
            a = m - 3
            direct = {(D, j) for D in dyck_words(m)
                      for j in range(a + 1, components(D) + 1)}
            represented = {self.m.record_word(key, a): key for key in self.m.catalog(a)}
            self.assertEqual(len(represented), len(self.m.catalog(a)))
            self.assertEqual(set(represented), direct, (m, a))
            for (D, j), key in represented.items():
                self.assertLessEqual(m - components(D), 2)
                self.assertEqual(statistics(D)["U"] + j + a + 1 -
                                 (m * (m - 1) // 2 + 2 * m - 4),
                                 self.m.source_offset(key), (m, key))
            self.assertEqual(len(direct), m * (m + 3) // 2)
            checked += len(direct)
        self.assertEqual(checked, 412)
        self.assertEqual(self.saved["catalog_coverage"]["legal_D_j_pairs"], 412)
        for row in self.saved["catalog_coverage"]["rows"]:
            self.assertTrue(row["exact_coverage"])
            self.assertEqual(row["legal_D_j_pairs"], row["catalog_D_j_pairs"])

    def test_04_direct_blocks_generic_normal_form_and_residuals(self):
        checked = 0
        for m in range(5, 8):
            a = m - 3
            for b in range(1, a):
                for key in self.m.catalog(a):
                    D, j = self.m.record_word(key, a)
                    direct = self.m.direct_normal_form(D, j, a, b)
                    generic = interface.depth_three_normal_form(D, j, a, b)
                    self.assertEqual(direct["UD"], generic["U_D"])
                    self.assertEqual(direct["U2"], generic["U2"])
                    self.assertEqual(direct["U3"], generic["U3"])
                    self.assertEqual(direct["z2"], generic["z2"])
                    self.assertEqual(direct["z3"], generic["z3"])
                    self.assertEqual(direct["residual"], generic["residual"])
                    certificate = self.m.record_certificate(m, key, b)
                    r2, r3 = self.m.residual_formula(key, a, b)
                    self.assertEqual(certificate["depth_two_residual"], r2)
                    self.assertEqual(certificate["third_cycle_residual"], r3)
                    self.assertEqual(certificate["source_minus_actual"], r2 + r3)
                    checked += 1
        self.assertEqual(checked, 179)
        replay = self.saved["direct_coordinate_replay"]
        self.assertEqual((replay["cells"], replay["records"]), (21, 1015))
        for row in replay["rows"]:
            self.assertTrue(row["source_actual_residual_formulas_verified"])

    def test_05_all_cells_and_composite_record_permutations(self):
        cells = self.saved["transport_replay"]["cells"]
        self.assertEqual(len(cells), 496)
        record_total = 0
        for cell in cells:
            m, a, b = cell["m"], cell["a"], cell["b"]
            permutation = self.m.transport_permutation(a, b)
            self.m.require_bijection(permutation, a)
            for source, actual in permutation.items():
                self.assertEqual(self.m.source_offset(source),
                                 self.m.actual_offset(actual, a, b), (m, b, source, actual))
            replay = self.m.cell_replay(m, b, permutation)
            self.assertEqual(replay, cell)
            self.assertEqual(cell["source_x"], cell["actual_x"])
            self.assertEqual(cell["source_x"], cell["closed_form_x"])
            self.assertEqual(cell["source_x"], cell["bounded_excess_source_x"])
            self.assertEqual(cell["source_x"], cell["G_source_x"])
            self.assertEqual(cell["source_minus_actual_x"], [])
            self.assertTrue(cell["explicit_record_permutation_verified"])
            self.assertTrue(cell["residual_decomposition_verified"])
            self.assertEqual(cell["permutation_steps_composed"], b - 1)
            self.assertEqual(cell["records"], m * (m + 3) // 2)
            for name in ("residual_histogram", "depth_two_residual_histogram",
                         "third_cycle_residual_histogram"):
                self.assertEqual(sum(value for _, value in cell[name]), cell["records"])
            record_total += cell["records"]
        self.assertEqual(record_total, 187240)

    def test_06_base_and_adjacent_b_permutations(self):
        base_rows = self.saved["base_permutation_replay"]["rows"]
        self.assertEqual(len(base_rows), 31)
        self.assertEqual(sum(row["records"] for row in base_rows), 8370)
        for row in base_rows:
            a = row["a"]
            permutation = self.m.base_permutation(a)
            self.m.require_bijection(permutation, a)
            for source, actual in permutation.items():
                self.assertEqual(self.m.source_offset(source),
                                 self.m.actual_offset(actual, a, 1))
            self.assertEqual(self.m.base_certificate(a), row)
        step_rows = self.saved["step_permutation_replay"]["rows"]
        self.assertEqual(len(step_rows), 465)
        self.assertEqual(sum(row["records"] for row in step_rows), 178870)
        for row in step_rows:
            a, b = row["a"], row["b"]
            permutation = self.m.step_permutation(a, b)
            self.m.require_bijection(permutation, a)
            for old, new in permutation.items():
                self.assertEqual(self.m.actual_offset(old, a, b),
                                 self.m.actual_offset(new, a, b + 1), (a, b, old, new))
            self.assertEqual(self.m.step_certificate(a, b), row)
        first = self.m.step_permutation(3, 1)
        self.assertEqual(first[("W", 1, 0)], ("E", 0, 1))
        self.assertEqual(first[("S", 2)], ("E", 1, 1))
        self.assertEqual(first[("W", 1, 2)], ("E", 1, 4))
        self.assertEqual(first[("S", 1)], ("W", 1, 2))
        self.assertEqual(first[("W", 1, 3)], ("S", 1))
        self.assertEqual(first[("E", 1, 4)], ("W", 1, 3))

    def test_07_examples_documentation_scope_and_four_end_outputs(self):
        examples = self.saved["explicit_examples"]
        smallest = examples["smallest_delta_three_cell"]
        self.assertEqual(smallest["records"], 20)
        self.assertEqual(len(smallest["record_rows"]), 20)
        self.assertEqual([value for _, value in smallest["source_x"]],
                         [1, 2, 2, 3, 3, 3, 2, 2, 1, 1])
        self.assertEqual([exponent for exponent, _ in smallest["source_x"]], list(range(9, 19)))
        self.assertEqual(examples["largest_b_m_seven_cell"]["records"], 35)
        self.assertEqual(len(examples["first_b_step"]["rows"]), 27)
        text = DOCUMENT_PATH.read_text()
        for fragment in ("271. Oblomkov 深度三", "引理271.1", "命题271.2",
                         "命题271.3", "引理271.4", "引理271.5", "定理271.6",
                         "L_a+T_a", "没有证明 \\(\\delta\\ge4\\)", "不自动开始第266轮"):
            self.assertIn(fragment, text)
        for digest in (EXPECTED_WITNESS_SHA256, EXPECTED_MAIN_SHA256,
                       EXPECTED_INDEPENDENT_SHA256, sha256(Path(__file__))):
            self.assertIn(digest, text)
        scope = self.saved["proof_scope"]
        self.assertIn("delta>=4", scope["not_proved"])
        self.assertIn("T_(m,3)=Q_(m,3)", scope["not_proved"])
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_three_delta_three_explicit_transport"])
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
            changed["round"] = 266
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-three-delta-three-explicit-transport*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_all_104_previous_core_files(self):
        expected = previous_core_hashes()
        self.assertEqual(len(expected), 104)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
