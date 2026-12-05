#!/usr/bin/env python3
"""第137轮：有界后缀饱和、精确年龄支集与高龄对角—总和刚性。"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_overflow_bounded_suffix_rigidity as absr
from typeb.rowmotion import area_four_shallow_overflow_window as asow

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区有界后缀刚性.json"
VERIFIER = ROOT / "测试" / "只读面积四越区有界后缀刚性验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_bounded_suffix_rigidity.py"
HASH = "f06448e1326644c4eef92027eadef94644997cabd94732dc72ac51cbd8be2be9"
OLD_WITNESSES = {
    "面积四越区对角尾输运.json": "f73c84883bcd1984a2a4e47905792b4a023fe540452a742c5e425653c2464c0f",
    "面积四越区曲率反转与端点识别.json": "5908b8f7c7da1040081f3d3a42d712ea6ab6d3e10abd198a5c0f93ebb6bc87e8",
    "面积四越区新生cohort支撑延拓.json": "6100826c4317edaafc115160d7c728ae8c219268adb9eea4b6d91c4e58bf3488",
    "面积四越区新生cohort支撑延拓有限审计.json": "1b3b38accb44e4a9da83f8d44da6529acc830611ca0160b42d6f88bb38f6588c",
    "面积四越区联合cohort延拓.json": "f52cce47e2527ddad93384b19a5eeb8fc5f400b19faabb448e9ec308e83b005e",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def environment() -> dict[str, str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    return env


class Round137Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = absr.build_analysis()
        cls.formula = cls.main["formula_path_certificate"]
        cls.direct = cls.main["direct_path_certificate"]
        cls.high = cls.main["high_age_certificate"]
        cls.sharp = cls.main["sharpness_certificate"]

    def test_01_witness_and_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 7252)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 137)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.main["metadata"]["exact_age_support_for_stable_compatible_bounded_suffix_rules_proved"])
        self.assertFalse(self.main["metadata"]["independent_natural_numerical_rule_for_all_ages_constructed"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_formula_and_direct_actual_path_counts(self) -> None:
        self.assertEqual(self.formula["shallow_pair_positions"], 32509)
        self.assertEqual(sum(self.formula["saturated_positions_by_q"]), 348355)
        self.assertEqual(self.formula["saturation_ages"], [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7])
        self.assertEqual(self.direct["actual_paths_checked"], 165)
        self.assertEqual((self.direct["stable_paths_checked"], self.direct["overflow_paths_checked"]), (34, 131))
        self.assertEqual(sum(self.direct["saturated_actual_path_checks_by_q"]), 699)

    def test_03_suffix_saturation_beyond_saved_window(self) -> None:
        for q in range(31):
            h = absr.saturation_age(q)
            universal = absr.universal_suffix(q)
            self.assertEqual(h, 0 if q == 0 else q // 2 + 1)
            for age in range(h, h + 5):
                for i, j in ((2, 3), (3, 4), (5, 9), (8, 10)):
                    self.assertEqual(absr.suffix(asow.shallow_pair_word(i, j, age), q), universal)
        self.assertEqual(absr.universal_suffix(1), "E")
        self.assertEqual(absr.universal_suffix(8), "NENENENE")
        self.assertEqual(absr.universal_suffix(9), "ENENENENE")

    def test_04_high_age_diagonal_sum_and_transport(self) -> None:
        self.assertEqual(self.high["high_age_rows_checked"], 585)
        self.assertEqual(self.high["diagonal_increments_equal_two_checked"], 520)
        self.assertEqual(self.high["prefix_T_i_increments_equal_one_checked"], 2340)
        self.assertEqual(self.high["zero_curvature_entries_checked"], 1820)
        for age in range(20):
            for z in range(15):
                layers = [absr.base_layer(age, x, z) for x in range(z + 1)]
                self.assertEqual(sum(layers), absr.base_layer_sum(age, z))
                self.assertEqual(layers[-1], 2 * max(2, age) + 2 * z + 1)
                if z:
                    previous = [absr.base_layer(age, x, z - 1) for x in range(z)]
                    self.assertEqual(layers[:-1], [v + 1 for v in previous])
                    self.assertEqual(layers[-1] - previous[-1], 2)

    def test_05_sharp_families_cover_every_allowed_age(self) -> None:
        self.assertEqual(self.sharp["families_checked"], 48)
        self.assertEqual(self.sharp["designated_age_positions_checked"], 2127)
        self.assertEqual(self.sharp["stable_positions_with_zero_correction_checked"], 2127)
        self.assertEqual(self.sharp["nontrivial_rows_checked"], 422)
        self.assertEqual(self.sharp["nontrivial_diagonal_increments_checked"], 374)
        for q in range(1, 17):
            h = absr.saturation_age(q)
            for age in range(q // 2 + 1):
                r = max(2, age)
                for z in range(h + 2):
                    row = absr.sharp_row(age, h, z)
                    for x in range(z + 1):
                        i, j = r + x, r + z + 1
                        self.assertEqual(absr.sharp_rule_correction(q, age, i, j, age), absr.sharp_A(x, h))
                        self.assertEqual(absr.sharp_rule_correction(q, age, i, j, i + 1), 0)
                        self.assertEqual(absr.sharp_rule_correction(q, age, i, j, h), 0)

    def test_06_explicit_q2_age1_counterexample(self) -> None:
        example = next(row for row in self.sharp["examples"]
                       if row["q"] == 2 and row["designated_age"] == 1)
        self.assertEqual(example["special_suffix"], "EE")
        self.assertEqual(example["universal_suffix"], "NE")
        self.assertEqual((example["eta_previous"], example["eta"], example["g"]), (0, 1, 1))
        self.assertEqual(example["layers"], [7, 8, 8])
        self.assertEqual((example["S"], example["base_S"]), (23, 24))
        row = absr.sharp_row(1, 2, 2)
        self.assertEqual(row["layers"], [7, 8, 8])
        self.assertEqual(row["sum_deviation"], 1)

    def test_07_minimum_window_is_sharp(self) -> None:
        data = self.main["minimum_window_certificate"]
        self.assertEqual(data["excluded_smaller_window_checks"], 43)
        for row in data["rows"]:
            age, q_min = row["age"], row["minimum_window"]
            self.assertEqual(q_min, 1 if age == 0 else 2 * age)
            i, j = max(2, age), max(2, age) + 1
            word = asow.shallow_pair_word(i, j, age)
            for q in range(q_min):
                self.assertGreaterEqual(age, absr.saturation_age(q))
                self.assertEqual(absr.suffix(word, q), absr.universal_suffix(q))
            self.assertNotEqual(absr.suffix(word, q_min), absr.universal_suffix(q_min))

    def test_08_main_construction_never_reads_saved_targets(self) -> None:
        with mock.patch.object(research, "load_targets",
                               side_effect=AssertionError("target read")), \
             mock.patch.object(asow, "saved_target_audit",
                               side_effect=AssertionError("audit called")):
            rebuilt = absr.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("saved_target_orders", rebuilt)

    def test_09_field_byte_determinism_and_project_entry(self) -> None:
        self.assertEqual(serialized(self.main), WITNESS.read_bytes())
        self.assertEqual(absr.verify_witness()["sharp_vertical_curvature_families_checked"], 48)
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["formula_saturated_positions"], 348355)

    def test_10_standard_library_independent_replay(self) -> None:
        result = subprocess.run([sys.executable, str(VERIFIER)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["sha256"], HASH)
        self.assertEqual(output["bytes"], 7252)
        self.assertEqual(output["sharp_vertical_curvature_families_checked"], 48)
        self.assertTrue(output["byte_for_byte_replay"])

    def test_11_optimized_refusal_and_independent_optimized_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                 env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("optimized mode is refused", refused.stderr)
        result = subprocess.run([sys.executable, "-O", str(VERIFIER)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["sha256"], HASH)

    def test_12_tamper_refusal_no_overwrite_and_invalid_inputs(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            tampered = Path(directory) / "tampered.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["sharp_vertical_curvature_families_checked"] += 1
            tampered.write_bytes(serialized(raw))
            with self.assertRaises(ValueError):
                absr.verify_witness(tampered)
        with self.assertRaises(ValueError):
            absr.write_new({}, WITNESS)
        calls = [lambda: absr.suffix("NE", -1), lambda: absr.saturation_age(-1),
                 lambda: absr.base_layer_sum(0, -1), lambda: absr.sharp_A(-1, 1),
                 lambda: absr.sharp_rule_correction(0, 0, 2, 3, 0),
                 lambda: absr.sharp_rule_correction(2, 2, 3, 4, 0),
                 lambda: absr.sharp_row(0, 0, 1)]
        for call in calls:
            with self.assertRaises(ValueError):
                call()

    def test_13_ast_json_integer_types_and_no_solver_or_target_loading(self) -> None:
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        verifier = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", verifier)
        self.assertNotIn("import typeb", verifier)
        self.assertNotIn("load_targets", MODULE.read_text(encoding="utf-8"))
        def check(value) -> None:
            if isinstance(value, dict):
                for item in value.values():
                    check(item)
            elif isinstance(value, list):
                for item in value:
                    check(item)
            else:
                self.assertNotIsInstance(value, float)
        check(self.main)

    def test_14_sharp_sum_and_increment_formulas(self) -> None:
        for age in range(8):
            for h in range(1, 8):
                for z in range(12):
                    row = absr.sharp_row(age, h, z)
                    deviation = (z - h + 2) * (z - h + 1) // 2 if z >= h else 0
                    self.assertEqual(row["layer_sum"], row["base_layer_sum"] - deviation)
                    self.assertEqual(row["eta"], max(0, z - h + 1))
                    if z:
                        self.assertEqual(row["g"], 2 if z < h else 1)
        self.assertEqual(digest(WITNESS), HASH)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区有界后缀刚性.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第137轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("引理143.1", "定理143.2", "定理143.3", "有限计算143.4",
                       "348355", "2127", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第145轮", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T168", registry)
        self.assertIn("第137轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区有界后缀刚性验证.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertEqual(digest(WITNESS), HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
