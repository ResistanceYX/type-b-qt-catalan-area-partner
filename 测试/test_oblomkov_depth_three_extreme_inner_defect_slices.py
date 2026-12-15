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

from typeb.transport import oblomkov_depth_three_extreme_inner_defect_slices as extreme
from typeb.transport import oblomkov_depth_three_inner_pair_cycle_interface as interface
from typeb.transport.oblomkov_depth_one_component_triangle import (
    components, dyck_words, statistics,
)
from test_oblomkov_depth_three_inner_pair_cycle_interface import (
    previous_core_hashes as round263_previous_core_hashes,
)

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_three_extreme_inner_defect_slices.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度三极值内层切片验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-three-extreme-inner-defect-slices.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度三极值内层切片.md"
EXPECTED_WITNESS_SHA256 = "004db69fbf84141d19b1e947672545582043f08d8f237fe5f532ce724b88ee07"
EXPECTED_MAIN_SHA256 = "952768bf233b460832c848202752d82fda9c72cfd36d526126b6e35183168fce"
EXPECTED_INDEPENDENT_SHA256 = "cef96249485e3b67dc5d970d9de92ee214064630207848348f7040961ed7a00a"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def previous_core_hashes() -> dict[str, str]:
    expected = round263_previous_core_hashes()
    if len(expected) != 96:
        raise AssertionError(len(expected))
    expected.update({
        "src/typeb/transport/oblomkov_depth_three_inner_pair_cycle_interface.py":
            "9c1f86339717c02524c8c09fcd5e8bb524e4c73326da99816653a0930cb36d83",
        "测试/只读Oblomkov深度三内层对聚合与循环残差接口验证.py":
            "58e4d3704c4211d83b26fbed0720049e96b9a3dfd23b5343548c5d5d3a55a751",
        "测试/test_oblomkov_depth_three_inner_pair_cycle_interface.py":
            "5b109a93ae301aa21fe52f7eefa94eb234ad364c23f506ba31f796243faf6de8",
        "见证/运输/oblomkov-depth-three-inner-pair-cycle-interface.json":
            "10bc168a60b4d316043a720677075775284a926c1a8a8891011efcd162afbe13",
    })
    return expected


def expected_residuals(m: int, delta: int, row: dict, b: int) -> tuple[int, int]:
    if delta == 1:
        return 0, 0
    if row["family"] == "star":
        return ((m - 2, 0) if row["j"] == m - 1 else (0, b))
    if row["s"] == m - 2:
        return 0, 0
    return ((-1, -1) if row["s"] < b else (-1, 0))


class DepthThreeExtremeInnerDefectSlicesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = extreme
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        self.assertEqual(len(self.raw), 5176628)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (264, 270))
        summary = self.saved["summary"]
        self.assertEqual((summary["extreme_cells"], summary["extreme_records"]), (1089, 14113))
        self.assertEqual((summary["delta_one_cells"], summary["delta_one_records"]), (561, 561))
        self.assertEqual((summary["delta_two_cells"], summary["delta_two_records"]), (528, 13552))
        self.assertEqual(summary["general_source_cells_checked"], 84)
        self.assertEqual(summary["general_source_records_checked"], 13378)
        self.assertEqual(summary["catalog_D_j_pairs_checked"], 91)
        for key in ("bounded_excess_source_all_orders_proved",
                    "extreme_delta_one_transport_all_orders_proved",
                    "extreme_delta_two_transport_all_orders_proved",
                    "extreme_delta_two_interval_permutation_all_orders_proved",
                    "finite_checks_are_not_arbitrary_order_proof"):
            self.assertTrue(summary[key])
        for key in ("extreme_delta_three_or_higher_transport_all_orders_proved",
                    "fixed_inner_pair_transport_all_orders_proved",
                    "depth_three_source_transport_all_orders_proved",
                    "candidate234A_depth_two_proved", "candidate234B_depth_two_proved",
                    "candidate234_general_depth_proved", "arbitrary_k_kernel_formula_proved",
                    "target_four_branch_recursion_proved", "general_marginal_proved",
                    "natural_area_partner_found", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "main_merged", "uploaded", "next_round_started"):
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

    def test_02_bounded_excess_source_direct_and_G_closed_form(self):
        cells = records = 0
        for m in range(3, 10):
            N = m * (m - 1) // 2
            for delta in range(1, m - 1):
                a = m - delta
                for b in range(1, a):
                    direct = collections.Counter()
                    bounded_direct = collections.Counter()
                    for D in dyck_words(m):
                        UD = statistics(D)["U"]
                        for j in range(a + 1, components(D) + 1):
                            direct[UD + j + a + b] += 1
                        excess = m - components(D)
                        if excess < delta:
                            for t in range(delta - excess):
                                bounded_direct[N + 2 * m - 2 * delta + 1 + b -
                                               (N - UD) + t] += 1
                    bounded = self.m.bounded_excess_source(m, delta, b)
                    gaussian = self.m.inner_pair_source_closed_form(m, a, b)
                    self.assertEqual(direct, bounded_direct, (m, delta, b, "filtered direct"))
                    self.assertEqual(direct, bounded, (m, delta, b, "bounded excess"))
                    self.assertEqual(direct, gaussian, (m, delta, b, "G closed"))
                    cells += 1
                    records += sum(direct.values())
        self.assertEqual((cells, records), (84, 13378))
        replay = self.saved["general_extreme_source_replay"]
        self.assertEqual((replay["cells"], replay["records"]), (84, 13378))
        for row in replay["rows"]:
            self.assertEqual(row["source_direct_x"], row["bounded_excess_x"])
            self.assertEqual(row["source_direct_x"], row["G_closed_x"])
            self.assertEqual(row["direct_minus_bounded_x"], [])
            self.assertEqual(row["direct_minus_G_x"], [])

    def test_03_extreme_catalog_exact_coverage(self):
        checked = 0
        for m in range(3, 13):
            for delta in self.m.deltas_for_order(m):
                a = m - delta
                direct = {(D, j) for D in dyck_words(m)
                          for j in range(a + 1, components(D) + 1)}
                catalog = {(row["D"], row["j"]): row for row in self.m.extreme_catalog(m, delta)}
                self.assertEqual(len(catalog), len(self.m.extreme_catalog(m, delta)))
                self.assertEqual(set(catalog), direct, (m, delta))
                for (D, j), row in catalog.items():
                    self.assertLess(m - components(D), delta)
                    if row["family"] == "star":
                        self.assertEqual(D, "10" * m)
                    else:
                        s = row["s"]
                        self.assertEqual(D, "10" * s + "1100" + "10" * (m - s - 2))
                        self.assertEqual(j, m - 1)
                        self.assertEqual(m * (m - 1) // 2 - statistics(D)["U"], s + 1)
                checked += len(direct)
        self.assertEqual(checked, 91)
        self.assertEqual(self.saved["catalog_coverage"]["legal_D_j_pairs"], 91)
        for row in self.saved["catalog_coverage"]["rows"]:
            self.assertTrue(row["exact_coverage"])
            self.assertEqual(row["legal_D_j_pairs"], row["catalog_D_j_pairs"])

    def test_04_direct_blocks_generic_normal_form_and_residual_certificates(self):
        checked = 0
        for m in range(3, 9):
            for delta in self.m.deltas_for_order(m):
                a = m - delta
                for b in range(1, a):
                    for row in self.m.extreme_catalog(m, delta):
                        direct = self.m.direct_normal_form(row["D"], row["j"], a, b)
                        generic = interface.depth_three_normal_form(row["D"], row["j"], a, b)
                        self.assertEqual(direct["UD"], generic["U_D"])
                        self.assertEqual(direct["U2"], generic["U2"])
                        self.assertEqual(direct["U3"], generic["U3"])
                        self.assertEqual(direct["z2"], generic["z2"])
                        self.assertEqual(direct["z3"], generic["z3"])
                        self.assertEqual(direct["residual"], generic["residual"])
                        certificate = self.m.record_certificate(m, delta, row, b)
                        r2, r3 = expected_residuals(m, delta, row, b)
                        self.assertEqual(certificate["depth_two_residual"], r2)
                        self.assertEqual(certificate["third_cycle_residual"], r3)
                        self.assertEqual(certificate["source_minus_actual"], r2 + r3)
                        checked += 1
        self.assertEqual(checked, 136)

    def test_05_all_extreme_cells_and_explicit_interval_permutations(self):
        cells = self.saved["extreme_replay"]["cells"]
        self.assertEqual(len(cells), 1089)
        record_total = 0
        for cell in cells:
            m, delta, b = cell["m"], cell["delta"], cell["b"]
            self.assertEqual(cell["source_x"], cell["actual_x"])
            self.assertEqual(cell["source_x"], cell["bounded_excess_source_x"])
            self.assertEqual(cell["source_x"], cell["G_source_x"])
            self.assertEqual(cell["source_minus_actual_x"], [])
            self.assertTrue(cell["explicit_interval_permutation_verified"])
            self.assertTrue(cell["residual_decomposition_verified"])
            rows = []
            for row in self.m.extreme_catalog(m, delta):
                key = self.m.record_key(row)
                rows.append((key, self.m.source_exponent_formula(m, delta, row, b),
                             self.m.actual_exponent_formula(m, delta, row, b)))
            self.assertEqual([key for key, _, _ in sorted(rows, key=lambda item: item[1])],
                             cell["source_interval_order"])
            self.assertEqual([key for key, _, _ in sorted(rows, key=lambda item: item[2])],
                             cell["actual_interval_order"])
            N = m * (m - 1) // 2
            if delta == 1:
                exponent = N + 2 * m - 1 + b
                self.assertEqual(cell["source_x"], [[exponent, 1]])
                self.assertEqual(len(rows), 1)
            else:
                beta = N + m - 2 + b
                expected = list(range(beta, beta + m + 1))
                self.assertEqual(sorted(item[1] for item in rows), expected)
                self.assertEqual(sorted(item[2] for item in rows), expected)
                self.assertEqual(cell["source_x"], [[exponent, 1] for exponent in expected])
                self.assertEqual(len(rows), m + 1)
            self.assertEqual(sum(value for _, value in cell["residual_histogram"]), len(rows))
            self.assertEqual(sum(value for _, value in cell["depth_two_residual_histogram"]), len(rows))
            self.assertEqual(sum(value for _, value in cell["third_cycle_residual_histogram"]), len(rows))
            record_total += len(rows)
        self.assertEqual(record_total, 14113)

    def test_06_explicit_examples_residual_tables_and_star_boundary(self):
        examples = self.saved["explicit_examples"]
        first = examples["smallest_delta_two_cell"]
        self.assertEqual([x for x, _ in first["actual_x"]], [9, 10, 11, 12, 13])
        self.assertEqual(first["actual_interval_order"],
                         ["W2;j=3", "S;j=3", "W1;j=3", "S;j=4", "W0;j=3"])
        self.assertEqual(first["residual_histogram"],
                         [[-2, 1], [-1, 1], [0, 1], [1, 1], [2, 1]])
        self.assertEqual(first["depth_two_residual_histogram"], [[-1, 2], [0, 2], [2, 1]])
        self.assertEqual(first["third_cycle_residual_histogram"], [[-1, 1], [0, 3], [1, 1]])
        for cell in (first, examples["b_dependent_delta_two_cell"]):
            for row in cell["record_rows"]:
                catalog_row = {"family": row["family"], "s": row["s"], "j": row["j"]}
                r2, r3 = expected_residuals(cell["m"], cell["delta"], catalog_row, cell["b"])
                self.assertEqual((row["depth_two_residual"], row["third_cycle_residual"]), (r2, r3))
                self.assertEqual(row["source_minus_actual"], r2 + r3)
        self.assertFalse(examples["fixed_star_source_has_zero_defect"])
        self.assertTrue(examples["fixed_star_source_minus_actual_x"])

    def test_07_documentation_scope_and_four_end_canonical_outputs(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("270. Oblomkov 深度三极值内层切片",
                         "定理270.1", "引理270.2", "定理270.3", "定理270.4",
                         "命题270.5", "命题270.6", "W_{m,s}=(10)^s1100(10)^{m-s-2}",
                         "没有证明 \\(\\delta\\ge3\\) 的任意阶实际运输", "不自动开始第265轮"):
            self.assertIn(fragment, text)
        for digest in (EXPECTED_WITNESS_SHA256, EXPECTED_MAIN_SHA256,
                       EXPECTED_INDEPENDENT_SHA256, sha256(Path(__file__))):
            self.assertIn(digest, text)
        scope = self.saved["proof_scope"]
        self.assertIn("delta>=3", scope["not_proved"])
        self.assertIn("T_(m,3)=Q_(m,3)", scope["not_proved"])
        self.assertFalse(self.saved["summary"]["original_problem_solved"])
        self.assertFalse(self.saved["summary"]["next_round_started"])
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_three_extreme_inner_defect_slices"])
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
            changed["round"] = 265
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-three-extreme-inner-defect-slices*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_all_100_previous_core_files(self):
        expected = previous_core_hashes()
        self.assertEqual(len(expected), 100)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
