#!/usr/bin/env python3
"""第135轮：曲率保持反转、端点识别与目标无关有限等价类。"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from typeb.rowmotion import area_four_overflow_curvature_reversal as acr
from typeb.rowmotion import area_four_overflow_joint_cohort_extension as ajce
from typeb.rowmotion import area_four_overflow_newborn_support_extension as ans

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区曲率反转与端点识别.json"
VERIFIER = ROOT / "测试" / "只读面积四越区曲率反转与端点识别验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_curvature_reversal.py"
HASH = "5908b8f7c7da1040081f3d3a42d712ea6ab6d3e10abd198a5c0f93ebb6bc87e8"
OLD_WITNESSES = {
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


class Round135Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = acr.build_analysis()
        cls.algebra = cls.main["finite_algebra_cross_check"]
        cls.synthetic = cls.main["target_free_order10_example"]

    def test_01_witness_and_related_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 5312)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 135)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_finite_algebra_counts(self) -> None:
        self.assertEqual(self.algebra["oriented_recoveries"], 45075)
        self.assertEqual(self.algebra["nontrivial_reversals"], 1412)
        self.assertEqual(self.algebra["automatic_length1_or_length2_reversals"], 992)
        self.assertEqual(self.algebra["equal_endpoint_palindromic_curvature_fixed_points"], 637)
        self.assertEqual(self.algebra["by_old_length"], {
            "1": {"recoveries": 75, "nontrivial_reversals": 62},
            "2": {"recoveries": 1125, "nontrivial_reversals": 930},
            "3": {"recoveries": 3375, "nontrivial_reversals": 96},
            "4": {"recoveries": 10125, "nontrivial_reversals": 306},
            "5": {"recoveries": 30375, "nontrivial_reversals": 18},
        })

    def test_03_constructive_oriented_recovery(self) -> None:
        examples = [
            ([3], [3, 4]),
            ([7, 7], [5, 7, 7]),
            ([7, 7], [7, 7, 5]),
            ([0, 1, 2], [1, 2, 3, 4]),
            ([0, 1, 2], [4, 3, 2, 1]),
            ([0, 1, 2, 3], [1, 2, 3, 4, 5]),
        ]
        for old, layers in examples:
            value = acr.candidate_from_layers(old, layers)
            key = acr.oriented_key(old, value)
            rebuilt = acr.recover_candidate(old, *key)
            self.assertEqual(rebuilt["layers"], tuple(layers))
            self.assertEqual(acr.oriented_key(old, rebuilt), key)
            self.assertEqual(rebuilt["beta"], value["beta"])
            self.assertEqual(rebuilt["rho"], value["rho"])
        value = acr.candidate_from_layers([7, 7], [5, 7, 7])
        self.assertEqual(acr.oriented_key([7, 7], value), (-2, 19, 7))

    def test_04_reversal_involution_and_fixed_points(self) -> None:
        pairs = [([3], [3, 4]), ([7, 7], [5, 7, 7]),
                 ([0, 1, 2], [1, 2, 3, 4])]
        for old, layers in pairs:
            value = acr.candidate_from_layers(old, layers)
            other = acr.reversed_candidate(old, value)
            self.assertEqual(other["layers"], tuple(reversed(layers)))
            self.assertEqual(acr.reversed_candidate(old, other)["layers"], tuple(layers))
            self.assertEqual(acr.curvature_multiset_key(old, value),
                             acr.curvature_multiset_key(old, other))
            self.assertNotEqual(acr.oriented_key(old, value), acr.oriented_key(old, other))
        fixed = acr.candidate_from_layers([0, 0], [2, 5, 2])
        self.assertEqual(acr.reversed_candidate([0, 0], fixed)["layers"], (2, 5, 2))
        nonpal = acr.candidate_from_layers([0, 1, 2], [1, 2, 3, 5])
        with self.assertRaises(ValueError):
            acr.reversed_candidate([0, 1, 2], nonpal)

    def test_05_target_free_synthetic_census_and_explicit_pair(self) -> None:
        data = self.synthetic
        self.assertEqual(data["candidate_counts"],
                         {"0": 9, "1": 10, "2": 18, "3": 112, "4": 5})
        self.assertEqual(data["exact_completions"], 2170)
        self.assertEqual(data["curvature_multiset_equivalence_classes"], 1295)
        self.assertEqual(data["curvature_multiset_class_size_histogram"], {"1": 420, "2": 875})
        self.assertEqual(data["doubleton_reversed_age_census"], {"3": 875})
        self.assertEqual(data["curvature_multiset_tail_keys"], 2170)
        self.assertEqual(data["oriented_curvature_sum_tail_keys"], 2170)
        pair = data["explicit_reversal_pair"]
        left, right = pair["left"], pair["right"]
        self.assertEqual(left[3]["layers"], [5, 7, 7])
        self.assertEqual(right[3]["layers"], [7, 7, 5])
        self.assertEqual(left[3]["multiplicities"], right[3]["multiplicities"])
        self.assertEqual(left[3]["new_curvature"], right[3]["new_curvature"])
        self.assertEqual(pair["left_oriented_curvature_sum_tail"][3], [-2, 19, 7])
        self.assertEqual(pair["right_oriented_curvature_sum_tail"][3], [-2, 19, 5])
        self.assertEqual(left[4]["layers"], right[4]["layers"])
        for solution in (left, right):
            combined = Counter(value for row in solution for value in row["layers"])
            self.assertEqual([list(item) for item in sorted(combined.items())], data["residual"])

    def test_06_every_doubleton_is_exactly_one_reversal(self) -> None:
        previous, residual, old_layers = acr.synthetic_problem()
        options = ans.options_at_next_order(9, previous, residual)
        solutions = ans.enumerate_extensions(options, residual)
        groups = {}
        for solution in solutions:
            groups.setdefault(acr.solution_curvature_multiset_key(previous, solution), []).append(solution)
        doubletons = [group for group in groups.values() if len(group) == 2]
        self.assertEqual(len(doubletons), 875)
        for first, second in doubletons:
            different = [age for age in range(5)
                         if first[age]["layers"] != second[age]["layers"]]
            self.assertEqual(different, [3])
            self.assertEqual(first[3]["layers"], tuple(reversed(second[3]["layers"])))
            self.assertEqual(acr.curvature_multiset_key(old_layers[3], first[3]),
                             acr.curvature_multiset_key(old_layers[3], second[3]))

    def test_07_main_construction_never_reads_saved_targets(self) -> None:
        with mock.patch.object(ans, "saved_target_coverage_and_residuals",
                               side_effect=AssertionError("target read")), \
             mock.patch.object(ans, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")):
            rebuilt = acr.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("saved_target_orders", rebuilt)
        self.assertNotIn("KeyError: 10", json.dumps(rebuilt, ensure_ascii=False))

    def test_08_field_and_byte_determinism_and_project_entry(self) -> None:
        self.assertEqual(serialized(self.main), WITNESS.read_bytes())
        self.assertEqual(acr.verify_witness()["oriented_keys"], 2170)
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["curvature_multiset_classes"], 1295)

    def test_09_standard_library_independent_replay(self) -> None:
        result = subprocess.run([sys.executable, str(VERIFIER)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["sha256"], HASH)
        self.assertEqual(output["bytes"], 5312)
        self.assertEqual(output["oriented_recoveries_checked"], 45075)
        self.assertEqual(output["synthetic_exact_completions"], 2170)
        self.assertEqual(output["curvature_multiset_classes"], 1295)
        self.assertFalse(output["saved_target_read"])

    def test_10_optimized_refusal_and_optimized_independent_replay(self) -> None:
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
                acr.verify_witness(tampered)
        with self.assertRaises(ValueError):
            acr.write_new({}, WITNESS)

    def test_12_invalid_inputs_and_recovery_integrality(self) -> None:
        calls = [lambda: acr.candidate_from_layers([], [1]),
                 lambda: acr.reversed_candidate([0, 1, 2], acr.candidate_from_layers([0, 1, 2], [1, 2, 3, 5])),
                 lambda: acr.recover_candidate([0, 0], 0, 1, 0),
                 lambda: acr.recover_candidate([0], 0, 1, 0),
                 lambda: acr.oriented_key([0], {"layers": (1, 2), "newborn": True})]
        for call in calls:
            with self.assertRaises(ValueError):
                call()

    def test_13_ast_json_integer_types_and_no_solver_or_target_import(self) -> None:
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
        self.assertNotIn("from typeb.core import research", module)
        self.assertNotIn("load_targets", module)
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

    def test_14_low_length_transitions_recur_for_every_age(self) -> None:
        for age in range(20):
            birth = ajce.birth_order(age)
            self.assertEqual(ajce.cohort_length(birth, age), 1)
            self.assertEqual(ajce.cohort_length(birth + 1, age), 2)
            self.assertEqual(ajce.cohort_length(birth + 2, age), 3)
            for old in ([0], [7]):
                value = acr.candidate_from_layers(old, [old[0] + 1, old[0] + 3])
                self.assertEqual(acr.reversed_candidate(old, value)["layers"],
                                 tuple(reversed(value["layers"])))
            old = [0, 2]
            value = acr.candidate_from_layers(old, [1, 4, 6])
            self.assertEqual(acr.reversed_candidate(old, value)["layers"], (6, 4, 1))
        self.assertEqual(digest(WITNESS), HASH)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区曲率反转与端点识别.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第135轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("定理141.1", "定理141.2", "有限计算141.3", "1295", "875",
                       "45075", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第145轮", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T164", registry)
        self.assertIn("第135轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区曲率反转与端点识别验证.py", test_readme)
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
