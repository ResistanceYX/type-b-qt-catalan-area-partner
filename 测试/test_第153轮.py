#!/usr/bin/env python3
"""第153轮：前提撤回、截顶／深层双规范与局部路线恢复闸门。"""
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

from typeb.rowmotion import area_four_full_assignment_backlog as afab
from typeb.rowmotion import area_four_premise_retraction_gauge_audit as pga

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四前提撤回双规范审计.json"
VERIFIER = ROOT / "测试" / "只读面积四前提撤回双规范审计验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_premise_retraction_gauge_audit.py"
HASH = "6aab9f623ddfedc23cfa3997c1251716dd58346c4fa985cb0f03cf150bab4bd5"
OLD_WITNESSES = {
    "面积四越区饱和地板残差障碍.json": "6b29f61a035335a64eb64114a05d2955600ea2a4a4767aaa1ef696ef1487b5bd",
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


class Round153Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = pga.build_analysis()
        spec = importlib.util.spec_from_file_location("round153_independent_replay", VERIFIER)
        cls.replay = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()
        cls.oldest = afab.oldest_first_assignment(pga.MAX_LAYER)
        cls.cycled = pga.cycled_assignment(cls.oldest)
        cls.old_layers = pga.assignment_layers(cls.oldest)
        cls.new_layers = pga.assignment_layers(cls.cycled)

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 40005)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["date"]), (153, "2026-12-05"))
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["saved_target_compared"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["binary_assignment_variables_used"])
        self.assertFalse(meta["new_subsaturation_candidate_constructed"])
        self.assertFalse(meta["fixed_baseline_changed_or_replaced"])
        self.assertTrue(meta["formal_cap_models_are_existing_premise_audit_models_not_new_candidates"])
        self.assertTrue(meta["formal_deep_cycle_is_not_adopted_as_natural_assignment"])
        self.assertEqual(self.main["summary"], {
            "formula_shallow_states_per_cap": 32509,
            "formula_overflow_states_per_cap": 18271,
            "cap_overflow_differing_states": 18271,
            "cap_stable_differing_states": 0,
            "deep_assignment_layers_checked": 60,
            "deep_cycle_changed_bases": 3,
            "aggregate_orders": 20,
            "aggregate_model_evaluations": 80,
            "cycle_baseline_difference_orders": [3, 4],
            "direct_orders": 10,
            "direct_actual_paths": 605,
            "direct_shallow_type_firewall_paths": 165,
            "direct_deep_path_labels_changed": 27,
            "direct_four_model_assignments": 2420,
            "target_file_read": False,
            "round154_branch": "leave_local_layer_correction_framework",
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_cap_formula_support_unit_Ti_and_symmetry_separators(self) -> None:
        cert = self.main["cap_certificate"]
        self.assertEqual(cert["cap_parameters"], [1, 2])
        self.assertEqual((cert["stable_states_per_cap"], cert["overflow_states_per_cap"]),
                         (14238, 18271))
        self.assertEqual(cert["state_checks_including_both_caps"], 65018)
        self.assertEqual(cert["unit_Ti_edges_checked"], 65018)
        self.assertEqual(cert["cap1_minus_cap2_layer_differences_on_overflow_states"], 18271)
        self.assertEqual(cert["cap1_minus_cap2_layer_differences_on_stable_states"], 0)
        self.assertEqual(cert["last_overflow_Tj_age_change_at_(2,4,2)"], {"1": 1, "2": 0})
        self.assertEqual(cert["stable_cross_Tj_age_change_at_(2,4,3)"], {"1": 0, "2": 1})
        for n in range(3, 25):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    for cap in (1, 2):
                        expected = n - cap if age <= i else i + j
                        self.assertEqual(pga.cap_layer(i, j, age, cap), expected)
                        self.assertEqual(pga.cap_layer(i, j + 1, age, cap), expected + 1)
                    difference = pga.cap_layer(i, j, age, 1) - pga.cap_layer(i, j, age, 2)
                    self.assertEqual(difference, int(age <= i))
        self.assertFalse(cert["actual_target_compatibility_tested"])
        self.assertFalse(cert["new_subsaturation_candidate_constructed"])

    def test_03_deep_cycle_eligibility_quotas_union_and_exact_three_changes(self) -> None:
        cert = pga.validate_assignment_pair(self.oldest, self.cycled)
        self.assertEqual(cert, self.main["deep_cycle_certificate"])
        self.assertEqual(cert["changed_base_count"], 3)
        self.assertEqual(cert["eligible_bases_through_minimum_layer20_covered"], 1160)
        for key in ("all_layer_quotas_preserved", "all_eligibility_bounds_preserved",
                    "same_global_base_union_as_oldest_first", "full_coverage_inherited_from_oldest_first",
                    "fixed_base_deep_lift_preserved"):
            self.assertTrue(cert[key])
        expected = [(afab.j1(2), 2, 4), (afab.j1(3), 3, 2), (afab.pair(3, 2, 3), 4, 3)]
        changed = sorted((base, self.old_layers[base], self.new_layers[base])
                         for base in self.old_layers
                         if self.old_layers[base] != self.new_layers[base])
        self.assertEqual(changed, expected)
        self.assertEqual(set(self.old_layers), set(self.new_layers))
        for k, (before, after) in enumerate(zip(self.oldest, self.cycled), 1):
            self.assertEqual(len(before), len(after))
            self.assertEqual(len(after), k - 1)
            self.assertTrue(all(afab.minimum_layer(base) <= k for base in after))
        self.assertFalse(cert["actual_target_assignment_identified"])
        self.assertFalse(cert["alternative_adopted_as_new_baseline"])

    def test_04_aggregate_baseline_changes_only_at_orders3_and4(self) -> None:
        aggregate = self.main["aggregate_certificate"]
        self.assertEqual(aggregate["cycle_changes_baseline_distribution_orders"], [3, 4])
        self.assertEqual(aggregate["cycle_changes_overflow_distribution_orders"], [])
        self.assertEqual(aggregate["cap_changes_baseline_distribution_orders"], [])
        self.assertEqual(aggregate["cap_changes_overflow_distribution_orders"], list(range(4, 23)))
        for key in ("baseline_stable_fan_preserved_in_every_model",
                    "baseline_independent_of_cap_in_every_order",
                    "overflow_independent_of_deep_assignment_in_every_order"):
            self.assertTrue(aggregate[key])
        for n in range(3, 23):
            old_base, old_over, _ = pga.baseline_and_overflow(n, 1, self.old_layers)
            new_base, new_over, _ = pga.baseline_and_overflow(n, 1, self.new_layers)
            cap2_base, cap2_over, _ = pga.baseline_and_overflow(n, 2, self.old_layers)
            self.assertEqual(old_base, cap2_base)
            self.assertEqual(old_over, new_over)
            self.assertEqual(old_base == new_base, n not in (3, 4))
            self.assertEqual(old_over == cap2_over, n == 3)
        fourth = aggregate["order4_separation"]
        self.assertEqual(fourth["oldest_baseline_layers"], [[1, 1], [2, 2], [3, 1]])
        self.assertEqual(fourth["cycled_baseline_layers"], [[1, 1], [2, 2], [4, 1]])
        self.assertEqual(fourth["cap1_overflow_layers"], [[3, 1]])
        self.assertEqual(fourth["cap2_overflow_layers"], [[2, 1]])
        fifth = aggregate["rows"][2]
        self.assertEqual(len({json.dumps(model["baseline_layers"], sort_keys=True)
                              for model in fifth["models"]}), 1)

    def test_05_actual_path_census_inverse_and_abstract_distribution_agreement(self) -> None:
        rows = self.main["direct_orders"]
        self.assertEqual([row["order"] for row in rows], list(range(3, 13)))
        self.assertEqual([row["actual_nonrecursive_paths"] for row in rows],
                         [2, 5, 10, 18, 30, 47, 70, 100, 138, 185])
        self.assertEqual([row["shallow_type_firewall_paths"] for row in rows],
                         [0, 1, 3, 6, 10, 15, 21, 28, 36, 45])
        self.assertEqual([row["deep_labels_changed_by_cycle"] for row in rows],
                         [1, 2, 3, 3, 3, 3, 3, 3, 3, 3])
        self.assertEqual(sum(row["actual_path_cell_partition_inverse_checks"] for row in rows), 605)
        self.assertEqual(sum(row["model_assignments_checked"] for row in rows), 2420)
        for row in rows:
            self.assertTrue(row["abstract_and_actual_distributions_match_for_all_four_models"])
            counts = row["class_counts"]
            self.assertEqual(sum(counts.values()), row["actual_nonrecursive_paths"])
            self.assertEqual(counts["diagonal"], row["order"] - 2)
        replay_rows = self.independent["direct_orders"]
        self.assertEqual(replay_rows, rows)

    def test_06_order4_shallow_firewall_and_two_deep_actual_certificates(self) -> None:
        certificates = self.main["minimum_certificates"]
        shallow = certificates["order4_shallow_cap_separation"]
        self.assertEqual(shallow["path_word"], "NNENENEN")
        self.assertEqual(shallow["target"], [6, 4, 2])
        self.assertEqual({key: value["layer"] for key, value in shallow["labels"].items()}, {
            "cap1_oldest": 3, "cap1_cycled": 3, "cap2_oldest": 2, "cap2_cycled": 2,
        })
        deep = certificates["order4_deep_cycle_separation"]
        self.assertEqual([row["path_word"] for row in deep], ["NNEENNNE", "NNENNEEE"])
        self.assertEqual([row["target"] for row in deep], [[6, 5, 1], [6, 3, 2, 1]])
        self.assertEqual([{key: value["layer"] for key, value in row["labels"].items()}
                          for row in deep], [
            {"cap1_oldest": 2, "cap1_cycled": 4, "cap2_oldest": 2, "cap2_cycled": 4},
            {"cap1_oldest": 3, "cap1_cycled": 2, "cap2_oldest": 3, "cap2_cycled": 2},
        ])
        self.assertEqual(certificates["last_overflow_symmetry_separates_caps_at_state"], [2, 4, 2])
        self.assertEqual(certificates["stable_cross_symmetry_separates_caps_at_state"], [2, 4, 3])

    def test_07_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.serialized(self.independent), WITNESS.read_bytes())
        self.assertEqual(self.replay.serialized(self.main), self.replay.serialized(self.independent))
        self.assertNotIn("typeb", self.replay.__dict__)
        self.assertTrue(self.main["evidence_boundary"]["no_saved_residual_or_saved_target_was_read"])

    def test_08_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(HASH, result.stdout)
            self.assertIn('"direct_actual_paths": 605', result.stdout)
            self.assertIn('"target_file_read": false', result.stdout)
        wrong_hash = run_replay(expected_hash="0" * 64)
        self.assertNotEqual(wrong_hash.returncode, 0)
        self.assertIn("sha256 mismatch", wrong_hash.stderr)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["direct_actual_paths"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n", encoding="utf-8")
            result = run_replay(witness=bad, expected_hash=None)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("mismatch", result.stderr)
            with self.assertRaises(pga.VerificationError):
                pga.verify_witness(bad)

    def test_09_project_verify_optimized_refusal_invalid_inputs_and_no_overwrite(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"direct_actual_paths": 605', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with self.assertRaises(pga.VerificationError):
            pga.cap_layer(2, 3, 0, 3)
        with self.assertRaises(pga.VerificationError):
            pga.cycled_assignment(self.oldest[:3])
        with self.assertRaises(pga.VerificationError):
            pga.write_new({}, WITNESS)
        self.assertEqual(digest(WITNESS), HASH)

    def test_10_premise_matrix_two_gauge_split_and_branch_gate(self) -> None:
        matrix = self.main["premise_matrix"]
        self.assertEqual(len(matrix), 7)
        self.assertTrue(all(row["withdrawn_in_round153"] is False for row in matrix))
        self.assertEqual(self.main["definitions"]["two_gauge_split"],
                         "M(c,kappa)=B(kappa) disjoint-union O(c); B is cap-free and O is assignment-free")
        theorems = self.main["arbitrary_order_theorems"]
        self.assertTrue(all(theorems.values()))
        gate = self.main["branch_criterion"]
        self.assertFalse(gate["current_discriminant_certified"])
        self.assertEqual(gate["round154_branch"], "leave_local_layer_correction_framework")
        self.assertTrue(gate["local_route_may_resume_after_a_new_discriminant"])
        self.assertTrue(gate["not_an_impossibility_theorem_for_future_path_geometry"])
        boundary = self.main["evidence_boundary"]
        self.assertTrue(boundary["cap1_is_not_endorsed_and_cap2_is_not_replaced"])
        self.assertTrue(boundary["deep_cycle_is_not_endorsed_and_oldest_first_is_not_replaced"])
        self.assertTrue(boundary["no_target_free_naturalness_discriminant_has_been_constructed"])
        self.assertTrue(boundary["future_local_success_is_not_excluded"])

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
        for path in (MODULE, VERIFIER):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("saved_residuals(", text)
        verifier = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", verifier)
        self.assertNotIn("import typeb", verifier)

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
                   "面积四前提撤回双规范审计.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第153轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理159.1", "定理159.2", "定理159.3", "分支决定159.4",
                       "159.16", "不是“未来局部几何不可能成功”的定理", "不自行开始第154轮", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "深层重排", "聚合基线",
                       "不开始第154轮", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        for key in ("actual_target_assignment_identified", "actual_individual_target_exponents_identified",
                    "natural_area_partner_constructed", "arbitrary_order_actual_target_completion_constructed",
                    "C002_proved", "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(meta[key])
        self.assertFalse(self.main["evidence_boundary"]["original_problem_solved"])
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T199", "id: T200", HASH):
            self.assertIn(phrase, registry)
        self.assertIn("第153轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 159 | [面积四前提撤回双规范审计]", theorem_index)
        self.assertIn("当前面积四路线裁决（第153轮）",
                      (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四前提撤回双规范审计验证.py", test_readme)
        self.assertIn("test_第153轮.py", test_readme)

    def test_13_quick_entry_counts_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读面积四前提撤回双规范审计验证.py")', quick)
        self.assertIn('run("src/typeb/rowmotion/area_four_premise_retraction_gauge_audit.py", "--verify")', quick)
        self.assertEqual(digest(WITNESS), HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
