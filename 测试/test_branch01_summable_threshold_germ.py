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
from typeb.transport import branch01_summable_threshold_germ as subject

INDEPENDENT = ROOT / "测试/只读分支01第069轮可和阈值左胚验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的可和阈值与左胚跳变.md"
RECORD = ROOT / "思维过程/分支01/第069轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
OWN_CLAIM_IDS = {"B01-T178", "B01-T179"}


def load_independent():
    spec = importlib.util.spec_from_file_location("round069_readonly", INDEPENDENT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class SummableThresholdGermTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = subject.audit_payload()
        cls.result = cls.payload["result"]

    def test_general_summable_threshold_law(self):
        law = self.result["summable_threshold_germ_law"]
        self.assertTrue(law["compact_metrizable_zero_direction_product"])
        self.assertTrue(law["continuous_threshold_on_zero_direction_product"])
        self.assertTrue(law["right_continuity_inherited"])
        self.assertTrue(law["left_germ_exactly_classified_by_support"])
        self.assertTrue(law["finite_support_attainment_is_exact_jump_obstruction"])
        self.assertTrue(law["top_level_left_continuous"])
        self.assertTrue(law["strict_lower_levels_dense_but_proper_at_top"])
        self.assertFalse(law["pointwise_first_appearance_equals_topological_left_jump"])
        self.assertFalse(law["arbitrary_compact_set_valued_family_realization_claimed"])
        self.assertFalse(law["uniform_eventual_bound_claimed_in_general"])
        self.assertFalse(law["zero_value_denominator_convention_changed"])
        self.assertFalse(law["solver_used"])
        self.assertFalse(law["reads_target_coefficients"])
        self.assertIn("summable positive marker weights", law["hypothesis"])
        model = self.result["summable_threshold_germ_model"]
        self.assertEqual(model["threshold_formula"],
                         "tau(R_s)=sum_{i:s_i contains a_i}A_i")
        self.assertEqual(model["absolute_level_formula"],
                         "A_L={R_s:tau(R_s)<=L}")
        self.assertTrue(model["threshold_restriction_continuous"])
        self.assertTrue(model["threshold_uniformly_continuous_for_standard_product_metric"])
        self.assertEqual(model["state_space"],
                         "{B,A,AB}^N with the product topology, compact and metrizable")
        self.assertEqual(model["exact_optimal_visible_set"], "only the all-B baseline")
        self.assertEqual(model["time_relative_visible_set"], "the whole product state space")
        self.assertEqual(model["value_relative_visible_set"], "the whole product state space")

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
        self.assertIsNone(self.payload["previous_round_commit"])
        self.assertIn("Round 66 remains without formal objects",
                      self.payload["round_gap_boundary"])
        self.assertEqual(self.payload["previous_round_witness_sha256"],
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        self.assertIn("do not enumerate the countable product",
                      self.payload["finite_audit_boundary"])
        self.assertIn("not by enumeration", self.payload["geometric_audit_boundary"])
        statement = self.payload["claims"][0]["statement"]
        self.assertIn("finite-cost ordinary sequences", statement)
        self.assertIn("not used as a finite-cost approximant", statement)

    def test_finite_truncation_exhaustion(self):
        finite = self.result["finite_summable_audit"]
        expected = {
            "model_count": 24,
            "transversal_total": 43680,
            "gap_identity_check_count": 131040,
            "exact_optimal_transversal_total": 72,
            "zero_direction_transversal_total": 720,
            "violation_count": 0,
        }
        for name, value in expected.items():
            self.assertEqual(finite[name], value, name)
        self.assertEqual(finite["marker_counts"], [1, 2, 3, 4])
        self.assertEqual(finite["sizes"], [0, 1, 2, 3, 4, 5])
        self.assertEqual(finite["sample_times"], [2, 4, 16])
        self.assertEqual(finite["marker_weights"], "A_i=3^(-(i-1))")
        self.assertEqual(sum(3 ** m for m in range(1, 5)) *
                         sum(3 ** size for size in range(6)), 43680)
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

    def test_geometric_support_and_cylinder_audit(self):
        model = self.result["summable_threshold_germ_model"]
        self.assertEqual(model["spectrum_marker_counts"], [1, 2, 3, 4, 5, 6, 7, 8])
        self.assertEqual(model["finite_support_state_total"], 9840)
        self.assertEqual(model["geometric_subset_sum_count"], 510)
        self.assertEqual(model["fixed_marker_cylinder_check_count"], 2015538)
        self.assertEqual(model["finite_state_cutoff_gap_check_count"], 29520)
        self.assertEqual(model["finite_support_top_exclusion_check_count"], 9840)
        self.assertEqual(model["violation_count"], 0)
        for row in model["per_marker_count"]:
            m = row["marker_count"]
            self.assertEqual(row["finite_support_state_count"], 3 ** m)
            self.assertEqual(row["subset_sum_count"], 2 ** m)
            self.assertEqual(row["distinct_finite_prefix_threshold_count"], 2 ** m)
            self.assertEqual(row["fixed_marker_cylinder_check_count"], 3 ** m * 2 ** m)
            self.assertEqual(row["finite_state_cutoff_gap_check_count"], 3 * 3 ** m)
            self.assertEqual(row["finite_support_top_exclusion_check_count"], 3 ** m)
            self.assertEqual(row["maximum_finite_prefix_threshold"],
                             str(subject.geometric_partial(m)))
            self.assertTrue(row["unique_finite_prefix_subset_sums"])
            self.assertTrue(row["all_finite_support_thresholds_below_top"])

        # Separately named finite target audit: arbitrary positive non-geometric weights.
        weights = (Fraction(2, 7), Fraction(5, 3), Fraction(11, 10))
        states = list(itertools.product(range(3), repeat=3))
        thresholds = [subject.marker_threshold(state, weights) for state in states]
        for mask in range(8):
            required = {i for i in range(3) if (mask >> i) & 1}
            target = sum((weights[i] for i in required), Fraction(0))
            for state, value in zip(states, thresholds):
                support = {i for i, digit in enumerate(state) if digit}
                if required <= support:
                    self.assertGreaterEqual(value, target)
                    self.assertEqual(value == target, support == required)
        for threshold in thresholds:
            for exponent in (1, 2, 4):
                self.assertEqual(subject.cutoff_gap(threshold, exponent), threshold)

    def test_left_germ_and_dense_proper_top(self):
        model = self.result["summable_threshold_germ_model"]
        self.assertEqual(model["left_germ_formula"],
                         "A_{L-}={tau<L} union {tau=L and support is infinite}")
        self.assertEqual(model["level_minus_left_germ"],
                         "{R_s:tau(R_s)=L and support is finite}")
        self.assertEqual(model["strict_left_germ_jump_iff"],
                         "some finite-support state has threshold exactly L")
        self.assertTrue(model["top_left_germ_equals_level"])
        self.assertTrue(model["strict_lower_union_dense_proper_in_top"])
        self.assertTrue(model["all_top_threshold_states_have_full_infinite_support"])
        self.assertTrue(model["new_points_without_topological_left_jump"])
        self.assertEqual(model["top_approximation_certificate_count"], 17)
        self.assertEqual(model["top_approximant_cutoff_gap_check_count"], 51)
        rows = model["top_approximation_certificates"]
        for n, row in enumerate(rows):
            partial = Fraction(3, 2) * (1 - Fraction(1, 3 ** n))
            remainder = Fraction(3, 2) * Fraction(1, 3 ** n)
            self.assertEqual(row["fixed_coordinate_count"], n)
            self.assertEqual(row["partial_threshold"], str(partial))
            self.assertEqual(row["remaining_weight_modulus"], str(remainder))
            self.assertEqual(subject.geometric_partial(n), partial)
            self.assertEqual(subject.geometric_remainder(n), remainder)
            self.assertLess(partial, subject.TOP_TOTAL)
            self.assertGreater(remainder, 0)
        self.assertEqual(rows[-1]["remaining_weight_modulus"],
                         str(Fraction(1, 2 * 3 ** 15)))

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
        payload = independent.payload()
        self.assertEqual(payload, self.payload)
        self.assertEqual(independent.packed(payload), subject.canonical_bytes(self.payload))
        self.assertEqual(self.result["violation_count"], 0)

    def test_cli_audits_and_optional_replays(self):
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_summable_threshold_germ",
             "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
        ]
        if subject.WITNESS.exists():
            commands.extend([
                [sys.executable, "-m", "typeb.transport.branch01_summable_threshold_germ",
                 "--verify"],
                [sys.executable, str(INDEPENDENT), "--verify"],
            ])
        outputs = []
        for command in commands:
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                       PYTHONPATH=str(ROOT / "src"))
            outputs.append(subprocess.run(command, cwd=ROOT, env=env, check=True,
                                          capture_output=True, timeout=240).stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(json.loads(outputs[0]), self.payload)
        if len(outputs) == 4:
            self.assertEqual(outputs[2], outputs[3])
            self.assertEqual(json.loads(outputs[2])["status"], "verified")

    def test_unique_witness_and_registry(self):
        if not subject.WITNESS.exists():
            self.skipTest("round-69 unique witness has not been created")
        raw = subject.WITNESS.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(raw, subject.canonical_bytes(saved))
        self.assertEqual(saved, self.payload)
        self.assertEqual(saved["round"], 69)
        self.assertEqual(saved["claim_ids"], ["B01-T178", "B01-T179"])
        self.assertIsNone(saved["previous_round_commit"])
        self.assertEqual(saved["previous_round_witness_sha256"],
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        self.assertEqual(saved["result_canonical_sha256"],
                         subject.canonical_sha256(saved["result"]))
        self.assertEqual(saved["result_canonical_bytes"],
                         len(subject.canonical_bytes(saved["result"])))
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(registry["snapshot"]["round066_formal_objects_created"], False)
        self.assertEqual(registry["snapshot"]["round069_direct_predecessor_round"], 68)
        self.assertEqual(len(registry["claims"]), 281)
        own_claims = [row for row in registry["claims"] if row["id"] in OWN_CLAIM_IDS]
        self.assertEqual([row["id"] for row in own_claims], ["B01-T178", "B01-T179"])
        for row in own_claims:
            self.assertEqual(len(row["witnesses"]), 1)
            witness = row["witnesses"][0]
            self.assertEqual(witness["path"],
                             "见证/运输/branch01-summable-threshold-germ.json")
            self.assertEqual(witness["sha256"], digest(subject.WITNESS))
            self.assertFalse(row["reads_target_coefficients"])
            self.assertFalse(row["solver_used"])

    def test_documentation_and_round_gap(self):
        self.assertTrue(THEOREM.exists() and RECORD.exists())
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T178", "B01-T179", "43680", "131040", "2015538",
                      "紧可度量化", "一致连续", "有限成本双截断序列", "左胚",
                      "稠密真子集", "第066轮仍无正式对象", "不声称任意紧集值族"):
            self.assertIn(token, text)
        record = RECORD.read_text(encoding="utf-8")
        self.assertIn("直接前序锁定第068轮", record)
        self.assertIn("不补写、不虚构第066轮", record)
        self.assertIn("不读取保存目标", self.payload["finite_audit_boundary"] + text)
        self.assertIn("不自动开始第070轮", record)

    def test_frozen_objects_and_git_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_secondary_visible_cluster.py":
                "f368b445650a4014bc50b27daa6587841c673d16a786e572549371f399e493bf",
            "测试/只读分支01第060轮可见聚点验证.py":
                "0c056edef70e585b6f3453929f3e7db4226ea409737e0b7c475f1ee252366970",
            "文档/分支01/定理/横超射线值的可见聚点集与有限实现.md":
                "7de03da89b4c01c3bb9d5a7645038917791837322a4bbeb45bff697759e2ac53",
            "思维过程/分支01/第060轮-2026-12-14.md":
                "0d247f767376e3de035fa00a388d0a63e7f21ab3cabf8f24608c76b51e6cbaef",
            "见证/运输/branch01-secondary-visible-cluster.json":
                "36c56fa3f48b66a0253fafab9f79cb2549b474e90a3032802758022d910b45ec",
            "src/typeb/transport/branch01_approximate_visible_hierarchy.py":
                "8e1e7bdf70d4bd5fd8a6549530697385b787268e9888103db3465dcbdcef24a0",
            "测试/只读分支01第061轮近似可见层级验证.py":
                "b1f5217bdb56b261698c15f8456ba75ba2a998eef912c069b0cbe80837795b07",
            "文档/分支01/定理/横超射线值的近似最优可见层级.md":
                "256ede86fa5e1a09e0c49641b3c58462bfa22185fbc3fe9022b58c9db9b0b178",
            "思维过程/分支01/第061轮-2026-12-14.md":
                "23d89c6a74aaf2b7c1815890ddc45b2c1d52f89004ee4de19f5caa83b88b8563",
            "见证/运输/branch01-approximate-visible-hierarchy.json":
                "50a3751fcf488e892cea2ced043f20c6fa35fe7b90318539dca9bd90b1ead8fb",
            "src/typeb/transport/branch01_relative_visible_closure.py":
                "0a625bee1dfac844e62a63f92d65291a98f2e7418947568a079bd952fc16a0c5",
            "测试/只读分支01第062轮相对可见闭包验证.py":
                "e0d2e58324391346e0124110a8fec9079239747a24c27c35d7f47ca7cbf9050c",
            "文档/分支01/定理/横超射线值的相对误差可见闭包.md":
                "ac43f4ae9013f2fe0644d033e0c0422cb84461b5c1ee8f82381044ae49109fe8",
            "思维过程/分支01/第062轮-2026-12-14.md":
                "d74420aaf6aac017134e9d08dea4d2cca7c7cc4272ec4c1d0d0e926d5ef10af7",
            "见证/运输/branch01-relative-visible-closure.json":
                "83d06cb7dcb5428dd55fb8411684229c41540198b02633e6f9a76d5ed134a018",
            "src/typeb/transport/branch01_value_relative_phase.py":
                "f662c577a3732824fa4f29be9500dc7297ef04e96da44080fefcb93f7dee741a",
            "测试/只读分支01第063轮值相对误差相变验证.py":
                "aa302c5423193d22c43fd072c37bd100a1d0df01ce6260a31e5936b2f3a8a05e",
            "文档/分支01/定理/横超射线值的值相对误差相变.md":
                "48a59e2626fcf21a772cc934c8be5f880a025caba69b6cdea78235b511087db9",
            "思维过程/分支01/第063轮-2026-12-14.md":
                "0b6131cf8257d427f85a9b8c695fc91c50ce8d6c92fdf667b5fad57eeb5a213a",
            "见证/运输/branch01-value-relative-phase.json":
                "ab96dde2f54840ff107319e192f8a9760e077090a258a0073acca60a3ef893e9",
            "src/typeb/transport/branch01_unbounded_intercept_visibility.py":
                "974934da80b65db7ca9fafe965066c026c48bfe77b8f5fe4918adeb113b935d5",
            "测试/只读分支01第064轮无限截距可见性验证.py":
                "2b14bc7709e2a28209d7f2db78639899266bfd54d5b53568d5330524e5fccbef",
            "文档/分支01/定理/横超射线值的无限截距可见性.md":
                "c0b0081653fe08a8f873bf00080fabab4a0513b57dc11a31f7d84185cdc4769e",
            "思维过程/分支01/第064轮-2026-12-14.md":
                "9d2fb7834b625fe98a0973bd809a96ff4f29f35d42bd44ba578af41608908d01",
            "见证/运输/branch01-unbounded-intercept-visibility.json":
                "843e159a5ab563456a3047766bfb47cdf6d1bf996b3a45e4a951e9b56aa8bdaf",
            "src/typeb/transport/branch01_sequential_visibility.py":
                "f0847b0a403051fd286069ab0dcc7f56b7893e0b1743bfe91e5de0818a17a60f",
            "测试/只读分支01第065轮序列可见性验证.py":
                "bb1b6ad115dd1a2fae86cbc841c8bbb7957f7058d75ea5840fc930117daae9a8",
            "文档/分支01/定理/横超射线值的序列可见性.md":
                "d9fb3739443a742a04f038ca964797bc30d32e86f00860c128acae10a5c55ae8",
            "思维过程/分支01/第065轮-2026-12-14.md":
                "727ff7b5e19631375b61d13765d4e3f4fb065b63ea41dd1f561abbbe072bbd17",
            "见证/运输/branch01-sequential-visibility.json":
                "64fa1083daba3fff1113795ba5a71221c56d1ad41fab6dd9bb593c43c2e516ef",
            "src/typeb/transport/branch01_absolute_infinite_intercept.py":
                "0da756c3def753595bf2e3a6fd245dda977ad4aeba98b41e3eda5677e002fbf0",
            "测试/只读分支01第067轮无限截距绝对误差验证.py":
                "1710e1fe3392c0a69986494e19d48e52dbf77019e1851067b3caa9fc415565cd",
            "文档/分支01/定理/横超射线值的无限截距绝对误差层级.md":
                "b40413c77f5336df23a11dbd6aa20307945a26cb007cb1963eb8090d01359345",
            "思维过程/分支01/第067轮-2026-12-14.md":
                "6967873c7017acfed73c5404c0a64a44ce90ea368815b92951686d0b647631fd",
            "见证/运输/branch01-absolute-infinite-intercept.json":
                "21bbb8f18d6e1c05b70e315db642306d73a5daf2c24fa2b612193817cce0dd7d",
            "src/typeb/transport/branch01_absolute_threshold_spectrum.py":
                "bfb0f834020cf5a9fe8e6e9a3e8cb85a88da3b610337f661c60cbb088af70a64",
            "测试/只读分支01第068轮绝对误差阈值谱验证.py":
                "49fffe5f55df49745df336db2c7022605a96627ce6df9400546625e53a11dd5f",
            "文档/分支01/定理/横超射线值的绝对误差阈值与跳变谱.md":
                "7b934e4a73f22e538be427e714e6e77a96399852bcfbd230615dbf58ebd461aa",
            "思维过程/分支01/第068轮-2026-12-14.md":
                "31d7e118ec7d1f034917aadf1ab08a557608eeeab17599686221f5cab292b819",
            "见证/运输/branch01-absolute-threshold-spectrum.json":
                "53c3dda3f22ac8b29f5161470deae8f92b45cc4dbd64fc12b0adcb9512dda8bb",
            "README.md":
                "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for path, expected in frozen.items():
            self.assertEqual(digest(ROOT / path), expected, path)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(self.payload["git_boundary"],
                         "NO_GIT_METADATA: local commit not performed")
        temporary = ROOT / "分支01/主张登记.yaml.wtmp-24FDZZ3F2BAID7JTPF677YP5YL"
        self.assertEqual(digest(temporary),
                         "3c067dc1ef291793e31b63fd970a5cfd9de601c48ebc9ac2f86a1c56f04d9868")
        self.assertFalse(list(ROOT.rglob("*.round68-tmp")))
        self.assertFalse(list(ROOT.rglob("*.round69-tmp")))
        self.assertFalse(list(ROOT.rglob("*.pyc")))
        self.assertFalse(list(ROOT.rglob("__pycache__")))


if __name__ == "__main__":
    unittest.main()
