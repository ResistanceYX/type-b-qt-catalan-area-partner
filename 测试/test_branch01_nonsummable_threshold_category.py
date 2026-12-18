from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_nonsummable_threshold_category as subject

INDEPENDENT = ROOT / "测试/只读分支01第070轮非可和阈值范畴验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的非可和阈值与范畴相变.md"
RECORD = ROOT / "思维过程/分支01/第070轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
OWN_CLAIM_IDS = {"B01-T180", "B01-T181"}


def load_independent():
    spec = importlib.util.spec_from_file_location("round070_readonly", INDEPENDENT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class NonsummableThresholdCategoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = subject.audit_payload()
        cls.result = cls.payload["result"]

    def test_general_extended_threshold_law(self):
        law = self.result["nonsummable_threshold_law"]
        self.assertIn("arbitrary positive real", law["hypothesis"])
        self.assertEqual(law["threshold_formula"],
                         "tau(R_s)=c(s), including tau(R_s)=infinity when c(s)=infinity")
        self.assertEqual(law["finite_level_formula"],
                         "for every finite L>=0, A_L={R_s:c(s)<=L}")
        self.assertTrue(law["infinite_threshold_states_belong_to_no_finite_absolute_error_level"])
        self.assertTrue(law["extended_lower_semicontinuity"])
        self.assertTrue(law["finite_sublevels_are_closed_compact"])
        self.assertTrue(law["strict_left_germ_jump_at_finite_L_iff_some_finite_support_state_has_cost_L"])
        self.assertTrue(law["infinite_support_finite_cost_attaining_states_belong_to_the_left_germ"])
        self.assertFalse(law["uniform_eventual_budget_bound_claimed"])
        self.assertFalse(law["reads_saved_target"])
        self.assertFalse(law["calls_solver"])
        category = self.result["category_classification"]
        self.assertTrue(category["compact_metrizable_product_state_space"])
        self.assertTrue(category["finite_level_left_germ_formula_is_phase_independent"])
        non = law["non_summable_phase"]
        self.assertTrue(non["D_is_dense_proper_meager_F_sigma"])
        self.assertTrue(non["I_is_dense_comeager_G_delta"])
        self.assertTrue(non["continuity_points_are_exactly_I"])
        self.assertTrue(non["D_is_not_called_a_finite_top_level_A_S"])
        self.assertTrue(law["summable_phase"]["threshold_is_uniformly_continuous_for_the_standard_product_metric"])

    def test_main_construction_boundaries(self):
        source = Path(subject.__file__).read_text(encoding="utf-8")
        tree = ast.parse(source)
        imports = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imports.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imports.add(node.module or "")
        self.assertFalse(imports & {"numpy", "scipy", "requests", "z3"})
        self.assertNotIn("--force", source)
        self.assertEqual(source.count('path.open("xb")'), 1)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        called = {node.func.attr if isinstance(node.func, ast.Attribute) else
                  getattr(node.func, "id", "")
                  for node in ast.walk(build) if isinstance(node, ast.Call)}
        self.assertFalse(called & {"read_text", "read_bytes", "open"})
        self.assertEqual(self.result["direct_previous_round"], 69)
        self.assertTrue(self.result["no_formal_round_66_objects"])
        self.assertFalse(self.result["next_round_authorized"])
        self.assertEqual(self.result["previous_round_witness_sha256"],
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        witness = self.payload["witness"]
        self.assertEqual(witness["schema"],
                         "typeb.branch01.nonsummable-threshold-category.witness.v1")
        self.assertEqual(witness["claim_ids"], ["B01-T180", "B01-T181"])
        self.assertTrue(witness["boundaries"]["unique_witness_written_once"])
        self.assertTrue(witness["boundaries"]["finite_target_audit_separately_named"])
        self.assertFalse(witness["next_round_authorized"])

    def test_finite_truncation_exhaustion(self):
        finite = self.result["finite_marker_audit"]
        expected = {"model_count": 64, "transversal_total": 19200,
                    "gap_identity_check_count": 57600,
                    "exact_optimal_transversal_total": 192,
                    "zero_direction_transversal_total": 1920,
                    "violation_count": 0}
        for name, value in expected.items():
            self.assertEqual(finite[name], value, name)
        self.assertEqual(finite["families"], ["unit", "linear", "mixed", "geometric"])
        self.assertEqual(finite["marker_counts"], [1, 2, 3, 4])
        self.assertEqual(finite["sizes"], [0, 1, 2, 3])
        for row in finite["per_model"]:
            m, size = row["marker_count"], row["size"]
            self.assertEqual(row["transversal_count"], 3 ** (m + size))
            self.assertEqual(row["zero_direction_transversal_count"], 3 ** m)
            self.assertEqual(row["gap_identity_check_count"], 3 * 3 ** (m + size))
            self.assertEqual(row["exact_optimal_transversal_total"], 3)
        self.assertEqual(subject.finite_tail_ray(3, 2), Fraction(17, 8))
        self.assertEqual(subject.finite_tail_ray(2, 16), 2)
        self.assertEqual(subject.tail_choice_cost(2, 0),
                         (Fraction(3, 2), Fraction(1, 2)))

    def test_extended_threshold_cylinders_and_separate_finite_target(self):
        spectrum = self.result["extended_threshold_audit"]
        expected = {"row_total": 24, "state_total": 4368,
                    "fixed_marker_cylinder_total": 78120,
                    "finite_support_cutoff_check_total": 13104,
                    "left_germ_check_total": 13104, "violation_count": 0}
        for name, value in expected.items():
            self.assertEqual(spectrum[name], value, name)
        for row in spectrum["per_row"]:
            m = row["marker_count"]
            self.assertEqual(row["state_count"], 3 ** m)
            self.assertEqual(row["subset_threshold_count"], 2 ** m)
            self.assertEqual(row["fixed_marker_cylinder_count"], 5 ** m)
            self.assertEqual(row["finite_support_cutoff_check_count"], 3 * 3 ** m)
            self.assertEqual(row["finite_support_left_germ_check_count"], 3 * 3 ** m)
            self.assertEqual(row["maximum_prefix_threshold"],
                             str(subject.family_partial(row["family"], m)))
            if row["family"] == "geometric":
                self.assertEqual(row["distinct_threshold_count"], 2 ** m)
                self.assertFalse(row["total_weights_diverge"])
            else:
                self.assertTrue(row["total_weights_diverge"])
        self.assertEqual(sum(len(row["partial_sum_checkpoints"])
                             for row in spectrum["per_family_partial_sums"]), 68)

        # Separately named finite target: non-geometric arbitrary positive weights.
        weights = (Fraction(2, 7), Fraction(5, 3), Fraction(11, 10))
        states = list(itertools.product(range(3), repeat=3))
        for mask in range(8):
            required = {i for i in range(3) if (mask >> i) & 1}
            target = sum((weights[i] for i in required), Fraction(0))
            for state in states:
                support = {i for i, digit in enumerate(state) if digit}
                if required <= support:
                    value = subject.marker_threshold(state, weights)
                    self.assertGreaterEqual(value, target)
                    self.assertEqual(value == target, support == required)

    def test_adaptive_visibility_and_mixed_attainer(self):
        visibility = self.result["adaptive_visibility_audit"]
        self.assertEqual(visibility["schedule_count"], 64)
        self.assertEqual(visibility["relative_bound_check_count"], 128)
        self.assertEqual(visibility["schedule_gap_check_count"], 64)
        self.assertTrue(visibility["fixed_time_2_to_K_is_not_used_for_divergent_prefix_costs"])
        self.assertTrue(visibility["adaptive_time_acceleration_used"])
        self.assertTrue(visibility["all_product_states_are_time_relative_and_value_relative_visible"])
        self.assertTrue(visibility["exact_visibility_locus_remains_the_all_B_basepoint"])
        for row in visibility["schedule"]:
            k = row["step"]
            value = Fraction(row["prefix_threshold"])
            j = row["tail_exponent"]
            self.assertEqual(j, k + (k * value.numerator + value.denominator - 1) //
                             value.denominator)
            self.assertLessEqual(Fraction(row["time_relative_ratio"]), Fraction(1, k))
            self.assertLessEqual(Fraction(row["value_relative_ratio"]), Fraction(1, k))
            self.assertEqual(subject.cutoff_gap(value, j), value)
        mixed = visibility["mixed_infinite_even_support_target"]
        self.assertEqual(mixed["target_threshold"], "1")
        self.assertTrue(mixed["target_belongs_to_left_germ_at_level_one"])
        self.assertTrue(mixed["strict_left_germ_jump_also_occurs_at_level_one"])
        self.assertEqual(mixed["approximant_count"], 17)
        self.assertEqual(mixed["cutoff_gap_check_count"], 51)
        for k, row in enumerate(mixed["approximants"]):
            self.assertEqual(row["partial_even_support_threshold"],
                             str(1 - Fraction(1, 2 ** k)))
            self.assertEqual(row["remainder"], str(Fraction(1, 2 ** k)))
        self.assertTrue(subject.left_germ_contains(Fraction(1), Fraction(1), True))
        self.assertFalse(subject.left_germ_contains(Fraction(1), Fraction(1), False))

    def test_independent_standard_library(self):
        independent = load_independent()
        source = INDEPENDENT.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.add(node.module or "")
        self.assertFalse(any(name.startswith("typeb") for name in imported))
        self.assertNotIn("--write-witness", source)
        self.assertNotIn("read_text", source)
        self.assertEqual(source.count("read_bytes"), 1)
        payload = independent.audit_with_modes()
        self.assertEqual(payload, self.payload)
        self.assertEqual(independent.packed(payload), subject.canonical_bytes(self.payload))
        self.assertEqual(self.result["violation_count"], 0)

    def test_cli_audits_and_optional_replays(self):
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_nonsummable_threshold_category",
             "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
            [sys.executable, "-m", "typeb.transport.branch01_nonsummable_threshold_category",
             "--audit-json", "--no-optimization", "--optimization-mode", "combined"],
            [sys.executable, str(INDEPENDENT), "--audit-json", "--no-optimization",
             "--optimization-mode", "combined", "--independent-algorithm"],
        ]
        if subject.WITNESS.exists():
            commands.extend([
                [sys.executable, "-m", "typeb.transport.branch01_nonsummable_threshold_category", "--verify"],
                [sys.executable, str(INDEPENDENT), "--verify"],
                [sys.executable, "-m", "typeb.transport.branch01_nonsummable_threshold_category",
                 "--verify", "--no-optimization", "--optimization-mode", "replay"],
                [sys.executable, str(INDEPENDENT), "--verify", "--no-optimization",
                 "--optimization-mode", "replay", "--independent-algorithm"],
            ])
        outputs = []
        for command in commands:
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
            outputs.append(subprocess.run(command, cwd=ROOT, env=env, check=True,
                                          capture_output=True, timeout=240).stdout)
        self.assertEqual(len(set(outputs[:4])), 1)
        self.assertEqual(json.loads(outputs[0]), self.payload)
        if len(outputs) == 8:
            self.assertEqual(len(set(outputs[4:])), 1)
            self.assertEqual(json.loads(outputs[4])["status"], "verified")

    def test_unique_witness_and_registry(self):
        if not subject.WITNESS.exists():
            self.skipTest("round-70 unique witness has not been created")
        raw = subject.WITNESS.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(raw, subject.canonical_bytes(saved))
        self.assertEqual(saved, self.payload["witness"])
        self.assertEqual(len(raw), self.payload["witness_bytes"])
        self.assertEqual(digest(subject.WITNESS), self.payload["witness_sha256"])
        self.assertEqual(saved["round"], 70)
        self.assertEqual(saved["claim_ids"], ["B01-T180", "B01-T181"])
        self.assertEqual(saved["audit"]["previous_round_witness_sha256"],
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(registry["snapshot"]["round066_formal_objects_created"], False)
        self.assertEqual(registry["snapshot"]["round070_direct_predecessor_round"], 69)
        self.assertEqual(len(registry["claims"]), 281)
        own = [row for row in registry["claims"] if row["id"] in OWN_CLAIM_IDS]
        self.assertEqual([row["id"] for row in own], ["B01-T180", "B01-T181"])
        for row in own:
            self.assertEqual(len(row["witnesses"]), 1)
            witness = row["witnesses"][0]
            self.assertEqual(witness["path"],
                             "见证/运输/branch01-nonsummable-threshold-category.json")
            self.assertEqual(witness["sha256"], digest(subject.WITNESS))
            self.assertFalse(row["reads_target_coefficients"])
            self.assertFalse(row["solver_used"])

    def test_documentation_and_round_gap(self):
        self.assertTrue(THEOREM.exists() and RECORD.exists())
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T180", "B01-T181", "19200", "57600", "78120",
                      "扩展下半连续", "稠密、真、贫乏", "comeager", "G_\\delta",
                      "有限成本双截断", "自适应加速", "左胚", "第066轮仍无正式对象",
                      "不声称存在对任意不可计算实输入的统一有限算法"):
            self.assertIn(token, text)
        record = RECORD.read_text(encoding="utf-8")
        self.assertIn("直接前序锁定第069轮", record)
        self.assertIn("不补写、不虚构第066轮", record)
        self.assertIn("不自动开始第071轮", record)
        self.assertIn("不读取保存目标", text + record)

    def test_frozen_objects_and_git_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_secondary_visible_cluster.py": "f368b445650a4014bc50b27daa6587841c673d16a786e572549371f399e493bf",
            "测试/只读分支01第060轮可见聚点验证.py": "0c056edef70e585b6f3453929f3e7db4226ea409737e0b7c475f1ee252366970",
            "文档/分支01/定理/横超射线值的可见聚点集与有限实现.md": "7de03da89b4c01c3bb9d5a7645038917791837322a4bbeb45bff697759e2ac53",
            "思维过程/分支01/第060轮-2026-12-14.md": "0d247f767376e3de035fa00a388d0a63e7f21ab3cabf8f24608c76b51e6cbaef",
            "见证/运输/branch01-secondary-visible-cluster.json": "36c56fa3f48b66a0253fafab9f79cb2549b474e90a3032802758022d910b45ec",
            "src/typeb/transport/branch01_approximate_visible_hierarchy.py": "8e1e7bdf70d4bd5fd8a6549530697385b787268e9888103db3465dcbdcef24a0",
            "测试/只读分支01第061轮近似可见层级验证.py": "b1f5217bdb56b261698c15f8456ba75ba2a998eef912c069b0cbe80837795b07",
            "文档/分支01/定理/横超射线值的近似最优可见层级.md": "256ede86fa5e1a09e0c49641b3c58462bfa22185fbc3fe9022b58c9db9b0b178",
            "思维过程/分支01/第061轮-2026-12-14.md": "23d89c6a74aaf2b7c1815890ddc45b2c1d52f89004ee4de19f5caa83b88b8563",
            "见证/运输/branch01-approximate-visible-hierarchy.json": "50a3751fcf488e892cea2ced043f20c6fa35fe7b90318539dca9bd90b1ead8fb",
            "src/typeb/transport/branch01_relative_visible_closure.py": "0a625bee1dfac844e62a63f92d65291a98f2e7418947568a079bd952fc16a0c5",
            "测试/只读分支01第062轮相对可见闭包验证.py": "e0d2e58324391346e0124110a8fec9079239747a24c27c35d7f47ca7cbf9050c",
            "文档/分支01/定理/横超射线值的相对误差可见闭包.md": "ac43f4ae9013f2fe0644d033e0c0422cb84461b5c1ee8f82381044ae49109fe8",
            "思维过程/分支01/第062轮-2026-12-14.md": "d74420aaf6aac017134e9d08dea4d2cca7c7cc4272ec4c1d0d0e926d5ef10af7",
            "见证/运输/branch01-relative-visible-closure.json": "83d06cb7dcb5428dd55fb8411684229c41540198b02633e6f9a76d5ed134a018",
            "src/typeb/transport/branch01_value_relative_phase.py": "f662c577a3732824fa4f29be9500dc7297ef04e96da44080fefcb93f7dee741a",
            "测试/只读分支01第063轮值相对误差相变验证.py": "aa302c5423193d22c43fd072c37bd100a1d0df01ce6260a31e5936b2f3a8a05e",
            "文档/分支01/定理/横超射线值的值相对误差相变.md": "48a59e2626fcf21a772cc934c8be5f880a025caba69b6cdea78235b511087db9",
            "思维过程/分支01/第063轮-2026-12-14.md": "0b6131cf8257d427f85a9b8c695fc91c50ce8d6c92fdf667b5fad57eeb5a213a",
            "见证/运输/branch01-value-relative-phase.json": "ab96dde2f54840ff107319e192f8a9760e077090a258a0073acca60a3ef893e9",
            "src/typeb/transport/branch01_unbounded_intercept_visibility.py": "974934da80b65db7ca9fafe965066c026c48bfe77b8f5fe4918adeb113b935d5",
            "测试/只读分支01第064轮无限截距可见性验证.py": "2b14bc7709e2a28209d7f2db78639899266bfd54d5b53568d5330524e5fccbef",
            "文档/分支01/定理/横超射线值的无限截距可见性.md": "c0b0081653fe08a8f873bf00080fabab4a0513b57dc11a31f7d84185cdc4769e",
            "思维过程/分支01/第064轮-2026-12-14.md": "9d2fb7834b625fe98a0973bd809a96ff4f29f35d42bd44ba578af41608908d01",
            "见证/运输/branch01-unbounded-intercept-visibility.json": "843e159a5ab563456a3047766bfb47cdf6d1bf996b3a45e4a951e9b56aa8bdaf",
            "src/typeb/transport/branch01_sequential_visibility.py": "f0847b0a403051fd286069ab0dcc7f56b7893e0b1743bfe91e5de0818a17a60f",
            "测试/只读分支01第065轮序列可见性验证.py": "bb1b6ad115dd1a2fae86cbc841c8bbb7957f7058d75ea5840fc930117daae9a8",
            "文档/分支01/定理/横超射线值的序列可见性.md": "d9fb3739443a742a04f038ca964797bc30d32e86f00860c128acae10a5c55ae8",
            "思维过程/分支01/第065轮-2026-12-14.md": "727ff7b5e19631375b61d13765d4e3f4fb065b63ea41dd1f561abbbe072bbd17",
            "见证/运输/branch01-sequential-visibility.json": "64fa1083daba3fff1113795ba5a71221c56d1ad41fab6dd9bb593c43c2e516ef",
            "src/typeb/transport/branch01_absolute_infinite_intercept.py": "0da756c3def753595bf2e3a6fd245dda977ad4aeba98b41e3eda5677e002fbf0",
            "测试/只读分支01第067轮无限截距绝对误差验证.py": "1710e1fe3392c0a69986494e19d48e52dbf77019e1851067b3caa9fc415565cd",
            "文档/分支01/定理/横超射线值的无限截距绝对误差层级.md": "b40413c77f5336df23a11dbd6aa20307945a26cb007cb1963eb8090d01359345",
            "思维过程/分支01/第067轮-2026-12-14.md": "6967873c7017acfed73c5404c0a64a44ce90ea368815b92951686d0b647631fd",
            "见证/运输/branch01-absolute-infinite-intercept.json": "21bbb8f18d6e1c05b70e315db642306d73a5daf2c24fa2b612193817cce0dd7d",
            "src/typeb/transport/branch01_absolute_threshold_spectrum.py": "bfb0f834020cf5a9fe8e6e9a3e8cb85a88da3b610337f661c60cbb088af70a64",
            "测试/只读分支01第068轮绝对误差阈值谱验证.py": "49fffe5f55df49745df336db2c7022605a96627ce6df9400546625e53a11dd5f",
            "文档/分支01/定理/横超射线值的绝对误差阈值与跳变谱.md": "7b934e4a73f22e538be427e714e6e77a96399852bcfbd230615dbf58ebd461aa",
            "思维过程/分支01/第068轮-2026-12-14.md": "31d7e118ec7d1f034917aadf1ab08a557608eeeab17599686221f5cab292b819",
            "见证/运输/branch01-absolute-threshold-spectrum.json": "53c3dda3f22ac8b29f5161470deae8f92b45cc4dbd64fc12b0adcb9512dda8bb",
            "src/typeb/transport/branch01_summable_threshold_germ.py": "4bf4003915aa28f02d4d650f80fa1478236928b0c66b68daabd4da9a5ec23cb1",
            "测试/只读分支01第069轮可和阈值左胚验证.py": "b072398869ad5e93d2fd3335c30777470eca630d61a58eaf061ce35579c134a4",
            "文档/分支01/定理/横超射线值的可和阈值与左胚跳变.md": "d2f09258f4c94765ded9ce683016d4ab6e6b44a8e38d78250bb58486fcc3967c",
            "思维过程/分支01/第069轮-2026-12-14.md": "0e0c9b3c2996e5121ed464074cb91dcf43e22555d094156d096ad888213a4bd6",
            "见证/运输/branch01-summable-threshold-germ.json": "09e34ae69dfe4e7caebd91b11a55c3f6bd05dd041238e65798efb3b027d3f7d2",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for path, expected in frozen.items():
            self.assertEqual(digest(ROOT / path), expected, path)
        self.assertFalse((ROOT / ".git").exists())
        temporary = ROOT / "分支01/主张登记.yaml.wtmp-24FDZZ3F2BAID7JTPF677YP5YL"
        self.assertEqual(digest(temporary),
                         "3c067dc1ef291793e31b63fd970a5cfd9de601c48ebc9ac2f86a1c56f04d9868")


if __name__ == "__main__":
    unittest.main()
