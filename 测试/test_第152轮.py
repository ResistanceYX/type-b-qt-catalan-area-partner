#!/usr/bin/env python3
"""第152轮：饱和地板残差障碍、最小失败证书及49路径隔离审计。"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_saturation_floor_residual_obstruction as sfo
from typeb.rowmotion import area_four_shallow_overflow_window as asow

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区饱和地板残差障碍.json"
VERIFIER = ROOT / "测试" / "只读面积四越区饱和地板残差障碍验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_saturation_floor_residual_obstruction.py"
HASH = "6b29f61a035335a64eb64114a05d2955600ea2a4a4767aaa1ef696ef1487b5bd"
OLD_WITNESSES = {
    "面积四越区后缀北步计数.json": "7288364be42e62b38b72b46ee2d57a6e519b9d3225655bcf50453fc0b74c61f9",
    "面积四越区后缀北步激活.json": "45306b16c02944f2ae67b09e032112d70e66fc87bab2fb0837057bd0b406436a",
    "面积四越区非仿射饱和包络.json": "59708a4b79de49b746ffb3a3fdc375a3a1c38f32abd49545fd56f005943b228a",
    "面积四越区顶层饱和几何.json": "a8401a5b092f7b604d15b8eaf235bf95b18329ef48b96a2bb73233f56e572073",
    "面积四越区横向边界对称.json": "ad3af8be296208b39453a9599b37d8c1d3e21aace5faf8bd57429473f021ae6d",
    "面积四越区横向年龄不变.json": "da1b4bd2ae9759f17fc10b22bfda389c6fabf6c8563e61e89e134b991f9c65a1",
    "面积四越区仿射NE输运.json": "44dae94ed390945cf32d0384d8fab2f499febe749759dcfa093a5ae505b4074e",
    "面积四越区仿射NE输运有限审计.json": "e51f884ad0c62be72248bab6d118789ad545fecf56f10ef5b8c5e59a3ca3e1c8",
    "面积四越区一般可分残差有限审计.json": "239421070eea6a66884125552026fe245a019daedf0a5815dc2296e18f353a17",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def environment() -> dict[str, str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    return env


def run_replay(optimized: bool = False, witness: Path = WITNESS,
               expected_hash: str | None = HASH) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(witness)]
    if expected_hash is not None:
        command += ["--sha256", expected_hash]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round152Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = sfo.build_saved_target_audit()
        spec = importlib.util.spec_from_file_location("round152_independent_replay", VERIFIER)
        cls.replay = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 30588)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["date"]), (152, "2026-12-05"))
        self.assertTrue(meta["audit_only_no_target_free_main_witness"])
        self.assertTrue(meta["target_file_read"])
        self.assertFalse(meta["used_in_main_construction"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["binary_assignment_variables_used"])
        self.assertEqual(meta["saved_target_orders_available"], [1, 9])
        self.assertEqual(meta["saved_residual_orders_available"], [4, 9])
        self.assertFalse(meta["order10_saved_residual_available"])
        self.assertEqual(self.main["summary"], {
            "saved_residual_orders": 6,
            "actual_overflow_paths": 49,
            "birth_paths": 21,
            "positive_age_paths": 28,
            "count_layers_outside_support": 49,
            "unit_layers_outside_support": 49,
            "envelope_feasible_paths": 0,
            "count_unit_differing_paths": 3,
            "full_count_rule_first_failure_order": 4,
            "positive_age_free_birth_rule_first_failure_order": 5,
            "whole_envelope_class_first_failure_order": 4,
            "earliest_count_unit_separation_order": 8,
            "saved_target_read": True,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_saved_source_residuals_and_order_census(self) -> None:
        self.assertEqual(self.main["saved_target_source"], sfo.EXPECTED_SOURCE)
        expected = {
            4: [[3, 1]], 5: [[4, 2], [5, 1]], 6: [[5, 3], [6, 2], [7, 1]],
            7: [[6, 1], [7, 4], [8, 3], [9, 1]],
            8: [[7, 2], [8, 1], [9, 5], [10, 3], [11, 2]],
            9: [[8, 3], [10, 1], [11, 6], [12, 4], [13, 2], [14, 1]],
        }
        rows = self.main["orders"]
        self.assertEqual([row["order"] for row in rows], list(range(4, 10)))
        self.assertEqual([row["overflow_paths"] for row in rows], [1, 3, 6, 9, 13, 17])
        self.assertEqual([row["birth_paths"] for row in rows], [1, 2, 3, 4, 5, 6])
        self.assertEqual([row["positive_age_paths"] for row in rows], [0, 1, 3, 5, 8, 11])
        self.assertEqual([row["residual_support_min"] for row in rows], [3, 4, 5, 6, 7, 8])
        self.assertEqual([row["residual_support_max"] for row in rows], [3, 5, 7, 9, 11, 14])
        for row in rows:
            n = row["order"]
            self.assertEqual(row["saved_residual_layers"], expected[n])
            self.assertEqual(sum(multiplicity for _, multiplicity in expected[n]),
                             row["overflow_paths"])
            self.assertEqual(row["saturation_layer_on_every_overflow_path"], n - 2)
            self.assertFalse(row["full_count_distribution_equals_residual"])
            self.assertFalse(row["full_unit_distribution_equals_residual"])

    def test_03_all_49_actual_paths_and_unified_saturation_ceiling(self) -> None:
        paths = [path for row in self.main["orders"] for path in row["paths"]]
        self.assertEqual(len(paths), 49)
        self.assertEqual(len({(path["order"], tuple(path["state"])) for path in paths}), 49)
        for row in self.main["orders"]:
            residual_layers = [layer for layer, _ in row["saved_residual_layers"]]
            for path in row["paths"]:
                n = path["order"]
                i, j, age = path["state"]
                word = path["path_word"]
                self.assertEqual((n, j + age + 1), (row["order"], n))
                self.assertEqual(word, asow.shallow_pair_word(i, j, age))
                self.assertEqual(len(word), 2 * n)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(len(research.path_cells(word)), 4)
                floor = i - age + 1
                self.assertEqual(path["naive_layer"], i + j)
                self.assertEqual(path["saturation_floor_D"], floor)
                self.assertEqual(path["saturation_layer"], n - 2)
                self.assertLess(n - 2, row["residual_support_min"])
                self.assertEqual(path["required_corrections_from_residual_support"],
                                 [i + j - layer for layer in residual_layers])
                self.assertEqual(floor - max(path["required_corrections_from_residual_support"]), 1)
                self.assertFalse(path["envelope_feasible"])
                self.assertFalse(path["count_layer_in_residual_support"])
                self.assertFalse(path["unit_layer_in_residual_support"])
                self.assertGreaterEqual(path["count_correction"], floor)
                self.assertGreaterEqual(path["unit_correction"], floor)

    def test_04_order4_whole_envelope_and_full_count_minimum_certificate(self) -> None:
        cert = self.main["minimum_certificates"]["order4_whole_envelope"]
        self.assertEqual(cert["state"], [2, 3, 0])
        self.assertEqual(cert["path_word"], "NNENENEN")
        self.assertEqual((cert["naive_layer"], cert["saturation_floor_D"],
                          cert["saturation_layer"], cert["required_corrections_from_residual_support"]),
                         (5, 3, 2, [2]))
        self.assertEqual((cert["count_correction"], cert["count_layer"],
                          cert["unit_correction"], cert["unit_layer"]), (3, 2, 3, 2))
        self.assertEqual(cert["saved_residual_layers"], [[3, 1]])
        self.assertEqual(cert["minimum_failure_order_for_full_count_rule"], 4)
        self.assertEqual(cert["minimum_failure_order_for_whole_envelope_class"], 4)
        self.assertEqual(cert["input_provenance"], "published/cyclic order-four saved target")
        self.assertIn("required H=2", cert["class_obstruction"])
        self.assertFalse(cert["count_unit_different"])

    def test_05_order5_positive_age_free_birth_minimum_certificate(self) -> None:
        cert = self.main["minimum_certificates"]["order5_positive_age_with_free_births"]
        self.assertEqual(cert["state"], [2, 3, 1])
        self.assertEqual(cert["path_word"], "NNENENENEE")
        self.assertEqual((cert["naive_layer"], cert["saturation_floor_D"],
                          cert["saturation_layer"], cert["required_corrections_from_residual_support"]),
                         (5, 2, 3, [1, 0]))
        self.assertEqual((cert["count_correction"], cert["count_layer"],
                          cert["unit_correction"], cert["unit_layer"]), (2, 3, 2, 3))
        self.assertEqual(cert["saved_residual_layers"], [[4, 2], [5, 1]])
        self.assertEqual(cert["minimum_failure_order_for_positive_age_count_with_free_births"], 5)
        self.assertEqual(cert["input_provenance"], "reported direct-computation order-five saved target")
        self.assertFalse(cert["count_unit_different"])
        rows = self.main["orders"]
        self.assertTrue(rows[0]["positive_age_aggregate_birth_completion_possible"])
        self.assertTrue(all(not row["positive_age_aggregate_birth_completion_possible"]
                            for row in rows[1:]))
        self.assertEqual(rows[0]["positive_age_paths"], 0)
        self.assertTrue(rows[1]["positive_age_negative_capacities"])

    def test_06_count_unit_common_failure_and_order8_separation(self) -> None:
        rows = self.main["orders"]
        self.assertEqual([row["count_unit_differing_paths"] for row in rows], [0, 0, 0, 0, 1, 2])
        differing = sorted((row["order"], path["state"]) for row in rows
                           for path in row["paths"] if path["count_unit_different"])
        self.assertEqual(differing, [(8, [3, 4, 3]), (9, [3, 5, 3]), (9, [4, 5, 3])])
        cert = self.main["minimum_certificates"]["order8_first_count_unit_separation_supplementary"]
        self.assertEqual(cert["path_word"], "NNENEENNENEENENE")
        self.assertEqual((cert["saturation_floor_D"], cert["count_correction"],
                          cert["count_layer"], cert["unit_correction"], cert["unit_layer"],
                          cert["required_corrections_from_residual_support"]),
                         (1, 3, 4, 2, 5, [0, -1, -2, -3, -4]))
        self.assertTrue(cert["first_actual_overflow_state_where_count_differs_from_unit"])
        self.assertTrue(cert["count_and_unit_both_below_residual_support"])
        self.assertIn("conditional SL2-string", cert["input_provenance"])
        self.assertTrue(self.main["conclusion"]["north_count_is_not_uniquely_or_specifically_falsified_by_this_audit"])
        self.assertTrue(self.main["conclusion"]["unit_activation_is_not_endorsed_by_this_audit"])

    def test_07_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.serialized(self.independent), WITNESS.read_bytes())
        self.assertFalse(self.independent["evidence_boundary"]["independent_replay_recomputes_saved_target_provenance"])
        self.assertEqual(self.replay.SOURCE, sfo.EXPECTED_SOURCE)
        self.assertEqual(self.replay.RESIDUAL_INPUT,
                         {n: [[key, value] for key, value in sorted(items.items())]
                          for n, items in sfo.EXPECTED_RESIDUALS.items()})

    def test_08_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(HASH, result.stdout)
            self.assertIn('"actual_overflow_paths": 49', result.stdout)
        wrong_hash = run_replay(expected_hash="0" * 64)
        self.assertNotEqual(wrong_hash.returncode, 0)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["actual_overflow_paths"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n", encoding="utf-8")
            result = run_replay(witness=bad, expected_hash=None)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("mismatch", result.stderr)
            with self.assertRaises(sfo.VerificationError):
                sfo.verify_witness(bad)

    def test_09_project_verify_optimized_refusal_invalid_inputs_and_no_overwrite(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"actual_overflow_paths": 49', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with self.assertRaises(ValueError):
            sfo.hnc_order((1, 3, 0))
        with self.assertRaises(sfo.VerificationError):
            sfo.certificate_from_path(self.main["orders"][0], (9, 9, 9))
        with self.assertRaises(sfo.VerificationError):
            sfo.write_new({}, WITNESS)
        self.assertEqual(digest(WITNESS), HASH)

    def test_10_saved_target_source_and_residual_tamper_rejection(self) -> None:
        original = json.loads(sfo.DEFAULT_TARGETS.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as folder:
            source_bad = Path(folder) / "source-bad.json"
            raw = json.loads(json.dumps(original))
            raw["source"] += " tampered"
            source_bad.write_text(json.dumps(raw), encoding="utf-8")
            with self.assertRaises(ValueError):
                sfo.build_saved_target_audit(source_bad)

            residual_bad = Path(folder) / "residual-bad.json"
            raw = json.loads(json.dumps(original))
            case4 = next(case for case in raw["cases"] if case["n"] == 4)
            term = next(term for term in case4["terms"] if term[0] == 4 and term[1] == 4)
            term[1] = 5
            residual_bad.write_text(json.dumps(raw), encoding="utf-8")
            with self.assertRaises(ValueError):
                sfo.build_saved_target_audit(residual_bad)
        self.assertEqual(digest(WITNESS), HASH)

    def test_11_ast_no_solver_target_isolation_and_json_integer_discipline(self) -> None:
        for path in (MODULE, VERIFIER, Path(__file__)):
            text = path.read_text(encoding="utf-8")
            tree = ast.parse(text)
            imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
                self.assertFalse(isinstance(node, ast.Assert), f"assert in {path}")
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        module_text = MODULE.read_text(encoding="utf-8")
        module_tree = ast.parse(module_text)
        functions = [node for node in module_tree.body if isinstance(node, ast.FunctionDef)]
        readers = []
        for node in functions:
            segment = ast.get_source_segment(module_text, node)
            if "saved_residuals(" in segment:
                readers.append(node.name)
            elif node.name != "build_saved_target_audit":
                self.assertNotIn("sc.saved_residuals", segment)
        self.assertEqual(readers, ["build_saved_target_audit"])
        verifier = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", verifier)
        self.assertNotIn("import typeb", verifier)
        self.assertNotIn("polynomials.json", verifier)
        self.assertNotIn("data/polynomials", verifier)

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
        check(self.independent)

    def test_12_theorem_log_registration_navigation_and_evidence_boundaries(self) -> None:
        theorem = (ROOT / "文档" / "定理" /
                   "面积四越区饱和地板残差障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第152轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理158.1", "定理158.2", "定理158.3", "命题158.4", "158.17",
                       "不是北步计数独有缺陷", "不开始第153轮", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "独立验证器不读取保存目标文件",
                       "规范排序", "NNENENEN", "不开始第153轮", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        for key in ("actual_target_assignment_identified", "actual_individual_target_exponents_identified",
                    "natural_area_partner_constructed", "arbitrary_order_actual_target_completion_constructed",
                    "C002_proved", "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(meta[key])
        boundary = self.main["evidence_boundary"]
        self.assertTrue(boundary["finite_saved_residuals_are_not_an_arbitrary_order_actual_target_theorem"])
        self.assertTrue(boundary["order4_and_order5_certificates_are_stronger_than_the_conditional_order7_through9_census"])
        self.assertTrue(boundary["fixed_baseline_is_not_claimed_to_be_uniquely_forced"])
        self.assertTrue(boundary["no_solver_or_parameter_search_used"])
        self.assertTrue(boundary["no_natural_statistic_or_complete_target_decomposition_claimed"])
        conclusion = self.main["conclusion"]
        self.assertTrue(conclusion["changing_fixed_baseline_is_not_excluded"])
        self.assertTrue(conclusion["subsaturation_rules_are_not_excluded"])
        self.assertTrue(conclusion["previous_target_free_transport_theorems_remain_valid"])

        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T197", "id: T198", HASH):
            self.assertIn(phrase, registry)
        self.assertIn("第152轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 158 | [面积四越区饱和地板残差障碍]", theorem_index)
        self.assertIn("第152轮", (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区饱和地板残差障碍验证.py", test_readme)
        self.assertIn("test_第152轮.py", test_readme)

    def test_13_quick_entry_counts_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读面积四越区饱和地板残差障碍验证.py")', quick)
        self.assertIn('run("src/typeb/rowmotion/area_four_overflow_saturation_floor_residual_obstruction.py", "--verify")',
                      quick)
        self.assertEqual(digest(WITNESS), HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
