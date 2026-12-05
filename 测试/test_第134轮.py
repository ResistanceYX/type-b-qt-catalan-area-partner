#!/usr/bin/env python3
"""第134轮：任意阶支撑延拓、新生cohort与目标缺阶边界。"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from typeb.rowmotion import area_four_overflow_frozen_cohort_curvature as afc
from typeb.rowmotion import area_four_overflow_joint_cohort_extension as ajce
from typeb.rowmotion import area_four_overflow_newborn_support_extension as ans

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区新生cohort支撑延拓.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区新生cohort支撑延拓有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区新生cohort支撑延拓验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_newborn_support_extension.py"
HASH = "6100826c4317edaafc115160d7c728ae8c219268adb9eea4b6d91c4e58bf3488"
AUDIT_HASH = "1b3b38accb44e4a9da83f8d44da6529acc830611ca0160b42d6f88bb38f6588c"
OLD_WITNESSES = {
    "面积四越区联合cohort延拓.json": "f52cce47e2527ddad93384b19a5eeb8fc5f400b19faabb448e9ec308e83b005e",
    "面积四越区联合cohort延拓有限审计.json": "cc907162076ba5df4d327f489478205f947f55003ff1cacde7e75c55bda7e09e",
    "面积四越区cohort曲率冻结.json": "79db930642ef4af47ee018296b8672af7d9c48a7071f50e51121a20e34bd4f54",
    "面积四越区cohort曲率冻结有限审计.json": "cfc82b297442780df5f7b8ee34c2c9af04322959fa0de1bcfb81cd6ee2575db3",
    "面积四越区纵向曲率输运.json": "2d7ae6b10440e60a256d6d4b70a439617c9b75c35e09f8cf0fdceca6d696d5a2",
    "面积四越区纵向曲率输运有限审计.json": "7222a6a87d1cf0a1af9f4f32dcd11a4fdba2d85116459ddedbf108096188db07",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def run_replay(optimized: bool = False, witness: Path = WITNESS,
               audit: Path = AUDIT, hashes: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(witness), "--audit-witness", str(audit)]
    if hashes:
        command += ["--sha256", HASH, "--audit-sha256", AUDIT_HASH]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round134Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = ans.build_analysis()
        cls.audit = ans.build_saved_target_audit()

    def test_01_dual_witnesses_and_related_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 22718)
        self.assertEqual(AUDIT.stat().st_size, 24932)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")), self.audit)
        self.assertEqual(self.main["metadata"]["round"], 134)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.audit["metadata"]["target_file_read"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_birth_and_capacity_boundaries(self) -> None:
        certificate = ans.birth_certificate()
        self.assertEqual(certificate["transitions_checked"], 56)
        self.assertEqual(certificate["new_cohort_births_checked"], 29)
        births = [(row["order"], row["age"]) for row in certificate["birth_rows"]]
        self.assertEqual(births[:5], [(5, 1), (6, 2), (8, 3), (10, 4), (12, 5)])
        self.assertEqual(births[-1], (60, 29))
        for n in range(4, 61):
            self.assertLessEqual(len([a for a in ans.active_ages(n)
                                      if ajce.birth_order(a) == n]), 1)
            self.assertEqual(ans.newborn_age(n),
                             next((a for a in ans.active_ages(n) if ajce.birth_order(a) == n), None))
        self.assertEqual(ans.active_ages(9), (0, 1, 2, 3))
        self.assertEqual(ans.active_ages(10), (0, 1, 2, 3, 4))
        self.assertEqual(ajce.total_capacity(10), 22)

    def test_03_independent_small_support_completeness(self) -> None:
        checked = 0
        for m in (1, 2, 3):
            for old in itertools.product((-1, 0, 1), repeat=m):
                for beta in range(-2, 3):
                    rhos = (None,) if m == 1 else range(-2, 3)
                    for rho in rhos:
                        for tail in range(-2, 3):
                            expected = ajce.shear_birth_extension(old, beta, rho, tail)
                            residual = Counter(expected["layers"])
                            options = ajce.options_for_previous(old, residual)
                            found = [c for c in options if c["layers"] == expected["layers"]]
                            self.assertEqual(len(found), 1)
                            for key in ("beta", "rho", "tail", "new_curvature"):
                                self.assertEqual(found[0][key], expected[key])
                            checked += 1
        self.assertEqual(checked, 4575)

    def test_04_general_options_include_newborn_and_respect_bounds(self) -> None:
        previous = ans.completion_from_signatures(ans.synthetic_signatures())
        residual = Counter({2: 9, 3: 6, 5: 3, 6: 1, 7: 3})
        options = ans.options_at_next_order(9, previous, residual)
        self.assertEqual({a: len(v) for a, v in options.items()},
                         {0: 9, 1: 10, 2: 18, 3: 112, 4: 5})
        for age, candidates in options.items():
            self.assertLessEqual(len(candidates), len(residual) ** (1 if age == 4 else 3))
            for candidate in candidates:
                self.assertLessEqual(Counter(candidate["layers"]), residual)
                self.assertEqual(candidate["newborn"], age == 4)
        self.assertEqual([c["layers"] for c in options[4]], [(2,), (3,), (5,), (6,), (7,)])
        for layer in (-4, 0, 11):
            table = ans.singleton_table(4, layer)
            self.assertEqual(ajce.layers_at(4, 0, table), [layer])
            self.assertEqual(table["A"], (0,))
            self.assertEqual(table["D"], (0,))

    def test_05_recursive_and_naive_global_enumeration_agree_on_small_case(self) -> None:
        previous = {0: ans.singleton_table(0, 3)}
        residual = Counter({4: 2, 5: 1})
        options = ans.options_at_next_order(4, previous, residual)
        recursive = ans.enumerate_extensions(options, residual)
        naive = []
        for chosen in itertools.product(*(options[a] for a in sorted(options))):
            combined = Counter(itertools.chain.from_iterable(c["layers"] for c in chosen))
            if combined == residual:
                naive.append(chosen)
        self.assertEqual({ans.solution_key(s) for s in recursive},
                         {ans.solution_key(s) for s in naive})
        self.assertEqual(ans.independent_cartesian_count(options, residual), len(naive))
        for solution in recursive:
            restored = ans.restore_next_completion(4, previous, solution)
            layers = [ajce.layers_at(a, len(t["A"]) - 1, t) for a, t in restored.items()]
            self.assertEqual(Counter(itertools.chain.from_iterable(layers)), residual)

    def test_06_synthetic_order10_counts_and_newborn_nonidentification(self) -> None:
        example = self.main["synthetic_newborn_example"]
        self.assertEqual(example["synthetic_residual"],
                         [[2, 9], [3, 6], [5, 3], [6, 1], [7, 3]])
        self.assertEqual(example["cartesian_product_size"], 907200)
        self.assertEqual(example["recursive_exact_completion_count"], 2170)
        self.assertEqual(example["independent_full_cartesian_exact_completion_count"], 2170)
        self.assertEqual(example["newborn_layer_value_census"],
                         [[2, 840], [3, 240], [5, 310], [6, 150], [7, 630]])
        self.assertEqual(sum(v for _, v in example["newborn_layer_value_census"]), 2170)
        self.assertEqual(example["prescribed_completion_occurrences"], 1)
        self.assertFalse(example["exact_residual_identifies_the_newborn_layer"])
        self.assertTrue(example["residual_is_synthetic_not_a_saved_target_prediction"])
        self.assertFalse(example["saved_target_read"])

    def test_07_saved_audit_replays_round133_and_does_not_invent_order10(self) -> None:
        self.assertEqual(self.audit["saved_target_orders"], list(range(1, 10)))
        self.assertEqual(self.audit["candidate_counts_by_age"],
                         {"0": 14, "1": 27, "2": 66, "3": 34})
        self.assertEqual(self.audit["cartesian_product_size"], 848232)
        self.assertEqual(self.audit["recursive_exact_completion_count"], 940)
        self.assertEqual(self.audit["independent_full_cartesian_exact_completion_count"], 940)
        self.assertEqual(self.audit["distinct_new_birth_curvature_triple_count"], 417)
        self.assertEqual(self.audit["canonical_completion"]["order9_layers"],
                         {"0": [10, 11, 12, 13, 14, 8], "1": [11, 11, 12, 13, 8],
                          "2": [8, 11, 12, 11], "3": [11, 12]})
        self.assertTrue(self.audit["order10_missing_from_saved_targets"])
        self.assertFalse(self.audit["metadata"]["order10_saved_residual_available"])
        self.assertFalse(self.audit["metadata"]["order10_saved_target_success_or_failure_claimed"])
        with self.assertRaises(KeyError):
            from typeb.core import research
            research.load_targets(str(ans.DEFAULT_TARGETS))[10]

    def test_08_main_build_isolated_from_saved_target_and_audit(self) -> None:
        with mock.patch.object(ans, "saved_target_coverage_and_residuals",
                               side_effect=AssertionError("target audit called")), \
             mock.patch.object(ans, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(ans.research, "load_targets",
                               side_effect=AssertionError("target read")):
            rebuilt = ans.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["summary"]["saved_target_read"])

    def test_09_arbitrary_signatures_and_strict_restoration_prefix(self) -> None:
        previous = ans.completion_from_signatures(ans.synthetic_signatures())
        residual = Counter({2: 9, 3: 6, 5: 3, 6: 1, 7: 3})
        options = ans.options_at_next_order(9, previous, residual)
        solutions = ans.enumerate_extensions(options, residual)
        expected = ((2,) * 7, (3,) * 6, (5, 6, 5, 2, 5), (7, 7, 7), (2,))
        selected = [s for s in solutions if ans.solution_key(s) == expected]
        self.assertEqual(len(selected), 1)
        restored = ans.restore_next_completion(9, previous, selected[0])
        ans.validate_completion(10, restored)
        for age in previous:
            for name in ("A", "B", "D"):
                self.assertEqual(restored[age][name][:len(previous[age][name])], previous[age][name])
        self.assertEqual(restored[4], ans.singleton_table(4, 2))
        self.assertEqual(ajce.second_differences([5, 6, 5, 2]), [-2, -2])

    def test_10_field_and_byte_deterministic_rebuild(self) -> None:
        self.assertEqual(ans.build_analysis(), self.main)
        self.assertEqual(ans.build_saved_target_audit(), self.audit)
        self.assertEqual(WITNESS.read_bytes(), serialized(self.main))
        self.assertEqual(AUDIT.read_bytes(), serialized(self.audit))
        self.assertEqual(ans.verify_witness()["synthetic_exact_completions"], 2170)
        self.assertEqual(ans.verify_audit_witness()["finite_completions_at_order9"], 940)

    def test_11_tamper_rejection_and_no_overwrite(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); bad = root / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["synthetic_exact_completions"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(ans.VerificationError):
                ans.verify_witness(bad)
            with self.assertRaises(ans.VerificationError):
                ans.write_new({}, bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("replay failed", rejected.stderr)
            self.assertEqual(run_replay(hashes=False).returncode, 0)

    def test_12_standard_library_replay_normal_mode(self) -> None:
        result = run_replay()
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["field_identical"] and output["byte_identical"])
        self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
        self.assertEqual(output["synthetic_exact_completions"], 2170)
        self.assertEqual(output["finite_completions_at_order9"], 940)
        self.assertEqual(output["small_support_crosscheck"]["prescribed_extensions_recovered"], 4575)
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])

    def test_13_optimized_refusal_and_optimized_independent_replay(self) -> None:
        env = os.environ.copy(); env["PYTHONPATH"] = str(ROOT / "src")
        refused = subprocess.run([sys.executable, "-O", "-m",
                                  "typeb.rowmotion.area_four_overflow_newborn_support_extension", "--verify"],
                                 cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        result = run_replay(optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["synthetic_cartesian_candidates_checked"], 907200)
        self.assertEqual(output["cartesian_candidates_checked"], 848232)
        self.assertFalse(output["order10_saved_residual_available"])

    def test_14_invalid_inputs_ast_json_types_and_no_solver(self) -> None:
        invalid = [lambda: ans.active_ages(3), lambda: ans.singleton_table(-1, 2),
                   lambda: ans.singleton_candidate("2"),
                   lambda: ans.validate_residual(Counter()),
                   lambda: ans.options_at_next_order(9, {}, Counter({2: 22})),
                   lambda: ans.enumerate_extensions({}, Counter({1: 1})),
                   lambda: ans.restore_next_completion(9, {}, ()),
                   lambda: ans.independent_cartesian_count({}, Counter({1: 1}))]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8")); imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        text = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", text); self.assertNotIn("import typeb", text)
        def check(value) -> None:
            if isinstance(value, dict):
                for item in value.values(): check(item)
            elif isinstance(value, list):
                for item in value: check(item)
            else:
                self.assertNotIsInstance(value, float)
        check(self.main); check(self.audit)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区新生cohort支撑延拓.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第134轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("定理140.1", "有限计算140.2", "非识别140.3", "907200", "2170",
                       "KeyError: 10", HASH, AUDIT_HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第145轮", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry); self.assertIn("id: T162", registry)
        self.assertIn("第134轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区新生cohort支撑延拓验证.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertEqual(digest(WITNESS), HASH); self.assertEqual(digest(AUDIT), AUDIT_HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
