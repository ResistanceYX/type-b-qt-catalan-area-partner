#!/usr/bin/env python3
"""第138轮：自适应末端年龄解码、年龄表表示与统一全年龄曲率族。"""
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
from typeb.rowmotion import area_four_overflow_adaptive_terminal_decoding as aatd
from typeb.rowmotion import area_four_shallow_overflow_window as asow

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区自适应末端解码.json"
VERIFIER = ROOT / "测试" / "只读面积四越区自适应末端解码验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_adaptive_terminal_decoding.py"
HASH = "7750d422ac5a01453d049e52fdd92ce06c301cbb2137667b50e99e9a1edbc637"
OLD_WITNESSES = {
    "面积四越区有界后缀刚性.json": "f06448e1326644c4eef92027eadef94644997cabd94732dc72ac51cbd8be2be9",
    "面积四越区对角尾输运.json": "f73c84883bcd1984a2a4e47905792b4a023fe540452a742c5e425653c2464c0f",
    "面积四越区曲率反转与端点识别.json": "5908b8f7c7da1040081f3d3a42d712ea6ab6d3e10abd198a5c0f93ebb6bc87e8",
    "面积四越区新生cohort支撑延拓.json": "6100826c4317edaafc115160d7c728ae8c219268adb9eea4b6d91c4e58bf3488",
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


class Round138Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = aatd.build_analysis()
        cls.formula = cls.main["formula_path_certificate"]
        cls.direct = cls.main["direct_path_certificate"]
        cls.uniform = cls.main["uniform_family_certificate"]
        cls.escape = cls.main["bounded_suffix_escape_certificate"]

    def test_01_witness_and_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 7970)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 138)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.main["metadata"]["all_stable_compatible_integer_age_tables_representable"])
        self.assertFalse(self.main["metadata"]["independent_natural_numerical_rule_for_all_ages_constructed"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_formula_and_direct_actual_path_counts(self) -> None:
        self.assertEqual(self.formula["shallow_pair_positions"], 32509)
        self.assertEqual(self.formula["stable_positions"], 14238)
        self.assertEqual(self.formula["overflow_positions"], 18271)
        self.assertEqual(self.formula["birth_positions"], 1653)
        self.assertEqual(self.formula["age_one_positions"], 1596)
        self.assertEqual(self.formula["periodic_positive_age_positions"], 29260)
        self.assertEqual(self.formula["maximum_decoded_age"], 56)
        self.assertEqual(self.formula["adaptive_terminal_letters_read"], 911905)
        self.assertEqual(self.direct["actual_paths_checked"], 165)
        self.assertEqual(self.direct["stable_paths_checked"], 34)
        self.assertEqual(self.direct["overflow_paths_checked"], 131)
        self.assertEqual(self.direct["adaptive_terminal_letters_read"], 705)

    def test_03_adaptive_decoder_and_sharp_read_length_beyond_witness(self) -> None:
        for age in range(41):
            for i, j in ((2, 3), (3, 4), (5, 9), (8, 10), (20, 25)):
                word = asow.shallow_pair_word(i, j, age)
                decoded, run, read = aatd.decode_terminal(word)
                self.assertEqual(decoded, age)
                self.assertEqual(run, 0 if age <= 1 else age - 1)
                self.assertEqual(read, 1 if age == 0 else 2 * age)
                self.assertEqual(aatd.length_age(i, j, word), age)
                self.assertEqual(aatd.minimum_window(age), read)
        self.assertEqual(aatd.decode_terminal(asow.shallow_pair_word(2, 3, 0)), (0, 0, 1))
        self.assertEqual(aatd.decode_terminal(asow.shallow_pair_word(2, 3, 1)), (1, 0, 2))
        self.assertEqual(aatd.decode_terminal(asow.shallow_pair_word(2, 3, 8)), (8, 7, 16))

    def test_04_arbitrary_stable_compatible_age_tables_are_represented(self) -> None:
        def table(i: int, j: int, age: int) -> int:
            return 0 if age >= i + 1 else 1000 - 17 * i + 23 * j - 31 * age
        for i, j in ((2, 3), (3, 8), (7, 9), (12, 18)):
            for age in range(2 * i + 5):
                word = asow.shallow_pair_word(i, j, age)
                expected = table(i, j, age)
                self.assertEqual(aatd.age_table_correction(i, j, word, table), expected)
                self.assertEqual(aatd.length_age_table_correction(i, j, word, table), expected)
                if age >= i + 1:
                    self.assertEqual(expected, 0)
        self.assertEqual(self.formula["arbitrary_age_table_positions_checked"], 32509)
        self.assertEqual(self.direct["arbitrary_age_table_paths_checked"], 165)

    def test_05_uniform_family_counts_and_general_formulas(self) -> None:
        self.assertEqual(self.uniform["rows_checked"], 143)
        self.assertEqual(self.uniform["designated_age_positions_checked"], 949)
        self.assertEqual(self.uniform["stable_zero_positions_checked"], 949)
        self.assertEqual(self.uniform["nonzero_diagonal_rows_checked"], 52)
        self.assertEqual(self.uniform["diagonal_increments_equal_two_checked"], 78)
        self.assertEqual(self.uniform["diagonal_increments_equal_one_checked"], 52)
        self.assertEqual(self.uniform["prefix_T_i_increments_equal_one_checked"], 806)
        self.assertEqual(self.uniform["curvature_entries_checked"], 676)
        self.assertEqual(self.uniform["rows_with_one_negative_curvature_checked"], 48)
        for age in range(21):
            r = max(2, age)
            for z in range(26):
                row = aatd.uniform_row(age, z)
                self.assertEqual(row["layers"], [2 * r + 1 + z + min(x, age) for x in range(z + 1)])
                self.assertEqual(row["H"], [max(0, x - age) for x in range(z + 1)])
                self.assertEqual(row["eta"], max(0, z - age))
                self.assertEqual(row["plateau_multiplicity"], max(1, z - age + 1))

    def test_06_explicit_uniform_examples(self) -> None:
        examples = {row["age"]: row for row in self.uniform["examples"]}
        self.assertEqual(examples[0]["layers"], [6, 6])
        self.assertEqual((examples[0]["S"], examples[0]["base_S"]), (12, 13))
        self.assertEqual(examples[1]["layers"], [7, 8, 8])
        self.assertEqual((examples[1]["S"], examples[1]["base_S"]), (23, 24))
        self.assertEqual(examples[1]["curvature"], [-1])
        self.assertEqual(examples[2]["layers"], [8, 9, 10, 10])
        self.assertEqual(examples[2]["curvature"], [0, -1])
        self.assertEqual(examples[12]["decoded_age_run_read"], [12, 11, 24])

    def test_07_one_rule_escapes_every_bounded_suffix_saturation_age(self) -> None:
        self.assertEqual(self.escape["saturation_ages_escaped_by_one_uniform_rule"], 13)
        for q in range(41):
            age = 0 if q == 0 else q // 2 + 1
            r = max(2, age)
            z = age + 1
            i, j = r + z, r + z + 1
            word = asow.shallow_pair_word(i, j, age)
            universal = "NE" * (q // 2) if q % 2 == 0 else "E" + "NE" * (q // 2)
            self.assertEqual(word[-q:] if q else "", universal)
            self.assertEqual(aatd.terminal_rule_correction(i, j, word), 1)
            self.assertEqual(aatd.length_rule_correction(i, j, word), 1)
            stable_word = asow.shallow_pair_word(i, j, i + 1)
            self.assertEqual(aatd.terminal_rule_correction(i, j, stable_word), 0)

    def test_08_main_construction_never_reads_saved_targets(self) -> None:
        with mock.patch.object(research, "load_targets",
                               side_effect=AssertionError("target read")), \
             mock.patch.object(asow, "saved_target_audit",
                               side_effect=AssertionError("audit called")):
            rebuilt = aatd.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("saved_target_orders", rebuilt)

    def test_09_field_byte_determinism_and_project_entry(self) -> None:
        self.assertEqual(serialized(self.main), WITNESS.read_bytes())
        self.assertEqual(aatd.verify_witness()["uniform_rows_checked"], 143)
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["formula_adaptive_letters_read"], 911905)

    def test_10_standard_library_independent_replay(self) -> None:
        result = subprocess.run([sys.executable, str(VERIFIER)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["sha256"], HASH)
        self.assertEqual(output["bytes"], 7970)
        self.assertEqual(output["uniform_rows_checked"], 143)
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
            raw["summary"]["uniform_rows_checked"] += 1
            tampered.write_bytes(serialized(raw))
            with self.assertRaises(ValueError):
                aatd.verify_witness(tampered)
        with self.assertRaises(ValueError):
            aatd.write_new({}, WITNESS)
        calls = [lambda: aatd.decode_terminal(""), lambda: aatd.decode_terminal("NENE"),
                 lambda: aatd.minimum_window(-1), lambda: aatd.uniform_correction(1, 2, 0),
                 lambda: aatd.uniform_correction(2, 3, -1), lambda: aatd.base_layer_sum(0, -1),
                 lambda: aatd.uniform_row(0, -1), lambda: aatd.length_age(2, 3, "NE")]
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

    def test_14_uniform_sum_increment_curvature_and_transport(self) -> None:
        for age in range(15):
            for z in range(20):
                row = aatd.uniform_row(age, z)
                deviation = (z - age) * (z - age + 1) // 2 if z > age else 0
                self.assertEqual(row["layer_sum"], row["base_layer_sum"] - deviation)
                expected = [-1 if age >= 1 and x == age else 0 for x in range(1, z)]
                self.assertEqual(row["curvature"], expected)
                if z:
                    previous = aatd.uniform_row(age, z - 1)
                    self.assertEqual(row["g"], 2 if z <= age else 1)
                    self.assertEqual(row["layers"][:-1], [v + 1 for v in previous["layers"]])
        self.assertEqual(digest(WITNESS), HASH)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区自适应末端解码.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第138轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("引理144.1", "定理144.2", "定理144.3", "推论144.4",
                       "有限计算144.5", "911905", "949", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第145轮", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T170", registry)
        self.assertIn("第138轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区自适应末端解码验证.py", test_readme)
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
