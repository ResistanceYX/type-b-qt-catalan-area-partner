#!/usr/bin/env python3
"""第136轮：对角尾输运、轨道方向证书与实际路径坐标分解。"""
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
from typeb.rowmotion import area_four_overflow_curvature_reversal as acr
from typeb.rowmotion import area_four_overflow_diagonal_tail_transport as adt
from typeb.rowmotion import area_four_overflow_joint_cohort_extension as ajce
from typeb.rowmotion import area_four_overflow_newborn_support_extension as ans

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区对角尾输运.json"
VERIFIER = ROOT / "测试" / "只读面积四越区对角尾输运验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_diagonal_tail_transport.py"
HASH = "f73c84883bcd1984a2a4e47905792b4a023fe540452a742c5e425653c2464c0f"
OLD_WITNESSES = {
    "面积四越区曲率反转与端点识别.json": "5908b8f7c7da1040081f3d3a42d712ea6ab6d3e10abd198a5c0f93ebb6bc87e8",
    "面积四越区新生cohort支撑延拓.json": "6100826c4317edaafc115160d7c728ae8c219268adb9eea4b6d91c4e58bf3488",
    "面积四越区新生cohort支撑延拓有限审计.json": "1b3b38accb44e4a9da83f8d44da6529acc830611ca0160b42d6f88bb38f6588c",
    "面积四越区联合cohort延拓.json": "f52cce47e2527ddad93384b19a5eeb8fc5f400b19faabb448e9ec308e83b005e",
    "面积四越区联合cohort延拓有限审计.json": "cc907162076ba5df4d327f489478205f947f55003ff1cacde7e75c55bda7e09e",
    "面积四越区cohort曲率冻结.json": "79db930642ef4af47ee018296b8672af7d9c48a7071f50e51121a20e34bd4f54",
    "面积四越区cohort曲率冻结有限审计.json": "cfc82b297442780df5f7b8ee34c2c9af04322959fa0de1bcfb81cd6ee2575db3",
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


class Round136Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = adt.build_analysis()
        cls.formula = cls.main["formula_path_certificate"]
        cls.direct = cls.main["direct_path_certificate"]
        cls.algebra = cls.main["finite_algebra_cross_check"]
        cls.synthetic = cls.main["target_free_order10_example"]

    def test_01_witness_and_related_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 5060)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 136)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.main["metadata"]["actual_path_coordinate_source_of_tail_constructed"])
        self.assertFalse(self.main["metadata"]["independent_natural_numerical_rule_for_H_or_tail_constructed"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_formula_and_direct_coordinate_partition(self) -> None:
        self.assertEqual(self.formula["old_cohort_transitions"], 867)
        self.assertEqual(self.formula["old_prefix_T_i_edges"], 17374)
        self.assertEqual(self.formula["old_tail_T_g_edges"], 867)
        self.assertEqual(self.formula["newborn_diagonal_singletons"], 29)
        self.assertEqual(self.formula["noninitial_positions_covered_exactly_once"], 18270)
        self.assertEqual(17374 + 867 + 29, 18270)
        self.assertEqual(self.direct["actual_paths_checked"], 131)
        self.assertEqual(self.direct["old_prefix_T_i_edges"], 98)
        self.assertEqual(self.direct["old_tail_T_g_edges"], 27)
        self.assertEqual(self.direct["newborn_diagonal_singletons"], 5)
        self.assertEqual(self.direct["noninitial_positions_covered_exactly_once"], 130)
        example = self.direct["T_g_non_suffix_example"]
        self.assertFalse(example["end_is_start_plus_fixed_suffix"])
        self.assertFalse(example["end_word"].startswith(example["start_word"]))

    def test_03_constructive_diagonal_recovery(self) -> None:
        examples = [([3], [3, 4]), ([7, 7], [5, 7, 7]), ([7, 7], [7, 7, 5]),
                    ([0, 1, 2], [1, 2, 3, 4]), ([0, 1, 2], [4, 3, 2, 1]),
                    ([0, 1, 2, 3], [1, 2, 3, 4, 5])]
        for old, layers in examples:
            value = acr.candidate_from_layers(old, layers)
            key = adt.diagonal_key(old, value)
            rebuilt = adt.recover_from_diagonal(old, *key)
            self.assertEqual(rebuilt["layers"], tuple(layers))
            self.assertEqual(adt.diagonal_key(old, rebuilt), key)
            self.assertEqual(key[2], layers[-1] - old[-1])
            self.assertEqual(rebuilt["tail"], old[-1] + key[2])
        value = acr.candidate_from_layers([7, 7], [5, 7, 7])
        self.assertEqual(adt.diagonal_key([7, 7], value), (-2, 19, 0))

    def test_04_reversal_increment_difference_and_fixed_points(self) -> None:
        for old, layers in [([3], [3, 4]), ([7, 7], [5, 7, 7]),
                            ([0, 1, 2], [1, 2, 3, 4])]:
            value = acr.candidate_from_layers(old, layers)
            data = adt.reversed_diagonal_keys(old, value)
            self.assertEqual(data["increment_difference"], layers[0] - layers[-1])
            self.assertNotEqual(data["original"], data["reversed"])
        fixed = acr.candidate_from_layers([0, 0], [2, 5, 2])
        data = adt.reversed_diagonal_keys([0, 0], fixed)
        self.assertEqual(data["original"], data["reversed"])
        self.assertEqual(data["increment_difference"], 0)
        nonpal = acr.candidate_from_layers([0, 1, 2], [1, 2, 3, 5])
        with self.assertRaises(ValueError):
            adt.reversed_diagonal_keys([0, 1, 2], nonpal)

    def test_05_synthetic_census_and_explicit_diagonal_H(self) -> None:
        data = self.synthetic
        self.assertEqual(data["exact_completions"], 2170)
        self.assertEqual(data["curvature_multiset_equivalence_classes"], 1295)
        self.assertEqual(data["curvature_multiset_class_size_histogram"], {"1": 420, "2": 875})
        self.assertEqual(data["reversal_doubletons_separated_by_diagonal_increment"], 875)
        self.assertEqual(data["unique_diagonal_oriented_solution_keys"], 2170)
        pair = data["explicit_age3_reversal_pair"]
        self.assertEqual(pair["old_tail_n_i_j"], [9, 4, 5])
        self.assertEqual(pair["new_penultimate_n_i_j_by_T_i"], [10, 4, 6])
        self.assertEqual(pair["new_tail_n_i_j_by_T_g"], [10, 5, 6])
        left, right = pair["sides"]
        self.assertEqual(left["layers"], [5, 7, 7])
        self.assertEqual(right["layers"], [7, 7, 5])
        self.assertEqual(left["diagonal_oriented_key"], [-2, 19, 0])
        self.assertEqual(right["diagonal_oriented_key"], [-2, 19, -2])
        self.assertEqual((left["diagonal_H_old"], left["diagonal_H_new"],
                          left["diagonal_H_increment"]), (2, 4, 2))
        self.assertEqual((right["diagonal_H_old"], right["diagonal_H_new"],
                          right["diagonal_H_increment"]), (2, 6, 4))

    def test_06_every_doubleton_is_separated_by_diagonal_increment(self) -> None:
        previous, residual, old_layers = acr.synthetic_problem()
        options = ans.options_at_next_order(9, previous, residual)
        solutions = ans.enumerate_extensions(options, residual)
        groups = {}
        for solution in solutions:
            groups.setdefault(acr.solution_curvature_multiset_key(previous, solution), []).append(solution)
        doubletons = [group for group in groups.values() if len(group) == 2]
        self.assertEqual(len(doubletons), 875)
        for first, second in doubletons:
            self.assertEqual(adt.diagonal_key(old_layers[3], first[3])[:2],
                             adt.diagonal_key(old_layers[3], second[3])[:2])
            self.assertNotEqual(adt.diagonal_key(old_layers[3], first[3])[2],
                                adt.diagonal_key(old_layers[3], second[3])[2])
            difference = (adt.diagonal_key(old_layers[3], second[3])[2] -
                          adt.diagonal_key(old_layers[3], first[3])[2])
            self.assertEqual(difference, first[3]["layers"][0] - first[3]["layers"][-1])

    def test_07_main_construction_never_reads_saved_targets(self) -> None:
        with mock.patch.object(research, "load_targets",
                               side_effect=AssertionError("target read")), \
             mock.patch.object(ans, "saved_target_coverage_and_residuals",
                               side_effect=AssertionError("target residual read")), \
             mock.patch.object(ans, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")):
            rebuilt = adt.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("saved_target_orders", rebuilt)
        self.assertNotIn("KeyError: 10", json.dumps(rebuilt, ensure_ascii=False))

    def test_08_field_and_byte_determinism_and_project_entry(self) -> None:
        self.assertEqual(serialized(self.main), WITNESS.read_bytes())
        self.assertEqual(adt.verify_witness()["synthetic_unique_diagonal_keys"], 2170)
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["formula_noninitial_positions_covered"], 18270)

    def test_09_standard_library_independent_replay(self) -> None:
        result = subprocess.run([sys.executable, str(VERIFIER)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["sha256"], HASH)
        self.assertEqual(output["bytes"], 5060)
        self.assertEqual(output["diagonal_oriented_recoveries_checked"], 45075)
        self.assertEqual(output["synthetic_unique_diagonal_keys"], 2170)

    def test_10_optimized_mode_refusal_and_independent_optimized_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                 env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("optimized mode is refused", refused.stderr)
        result = subprocess.run([sys.executable, "-O", str(VERIFIER)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["sha256"], HASH)

    def test_11_tamper_refusal_and_no_overwrite(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            tampered = Path(directory) / "tampered.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["synthetic_exact_completions"] += 1
            tampered.write_bytes(serialized(raw))
            with self.assertRaises(ValueError):
                adt.verify_witness(tampered)
        with self.assertRaises(ValueError):
            adt.write_new({}, WITNESS)

    def test_12_invalid_inputs_and_recovery_integrality(self) -> None:
        calls = [lambda: adt.diagonal_key([], {"layers": (1,), "newborn": False}),
                 lambda: adt.recover_from_diagonal([0], 0, 1, 0),
                 lambda: adt.recover_from_diagonal([0, 0], 0, 1, 0),
                 lambda: adt.recover_from_diagonal([0], None, 1, 0.5),
                 lambda: adt.transition_coordinates(4, 1),
                 lambda: adt.transition_coordinates(3, 0)]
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
        module = MODULE.read_text(encoding="utf-8")
        self.assertNotIn("load_targets", module)
        self.assertNotIn("build_saved_target_audit(", module)
        self.assertNotIn("saved_target_coverage_and_residuals(", module)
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

    def test_14_birth_and_tail_coordinates_recur_for_every_age(self) -> None:
        for age in range(20):
            birth = ajce.birth_order(age)
            self.assertEqual(adt.newborn_coordinate(birth),
                             (birth, max(2, age), max(2, age) + 1))
            for n in (birth, birth + 1, birth + 5):
                row = adt.transition_coordinates(n, age)
                m = row["old_length"]
                self.assertEqual(row["new_coordinates"][:m],
                                 [(i, j + 1) for i, j in row["old_coordinates"]])
                self.assertEqual(row["tail_edge"][0],
                                 (n, *row["old_coordinates"][-1]))
                self.assertEqual(row["tail_edge"][1],
                                 (n + 1, *row["new_coordinates"][-1]))
                old_tail = row["old_tail"]
                new_tail = row["new_tail_by_T_g"]
                self.assertEqual((new_tail[0] - old_tail[0],
                                  new_tail[1] - old_tail[1],
                                  new_tail[2] - old_tail[2]), (1, 1, 1))
        self.assertEqual(digest(WITNESS), HASH)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区对角尾输运.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第136轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("定理142.1", "定理142.2", "有限计算142.3", "18270",
                       "45075", "2170", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第145轮", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T166", registry)
        self.assertIn("第136轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区对角尾输运验证.py", test_readme)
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
