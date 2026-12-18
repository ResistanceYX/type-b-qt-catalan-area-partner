"""Round 060 focused tests; no repository-wide test discovery."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unittest
from fractions import Fraction

from typeb.transport import branch01_secondary_visible_cluster as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_secondary_visible_cluster.py"
READONLY = ROOT / "测试/只读分支01第060轮可见聚点验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的可见聚点集与有限实现.md"
WITNESS = ROOT / "见证/运输/branch01-secondary-visible-cluster.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第060轮-2026-12-14.md"
ROUND059_MODULE = ROOT / "src/typeb/transport/branch01_secondary_cluster_sharpness.py"
ROUND059_READONLY = ROOT / "测试/只读分支01第059轮二级聚点验证.py"
ROUND059_THEOREM = ROOT / "文档/分支01/定理/横超射线值的二级聚点逆命题边界.md"
ROUND059_RECORD = ROOT / "思维过程/分支01/第059轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-secondary-cluster-sharpness.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_060", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round060SecondaryVisibleClusterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_multi_arm_audit"]
        cls.infinite = cls.primary["infinite_multi_arm_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "扩展实值非负权重", "\\gamma<\\infty",
            "\\mathfrak V=\\bigcap_{T>0}\\mathfrak B_T", "非空紧致集",
            "有限交性质", "紧致Hausdorff空间", "邻域有向网",
            "\\bigcup_{(S_\\alpha)}\\mathfrak C((S_\\alpha))",
            "单网收敛与所有网公共极限", "公共极限", "各自收敛",
            "任意整数 \\(m\\ge1\\)", "任意非空 \\(J\\subseteq\\{1,\\ldots,m\\}\\)",
            "E_B(t)<E_A(t)", "逐组并", "\\mathfrak M_*=\\{R_1,\\ldots,R_m\\}",
            "\\mathfrak V=\\{R_j:j\\in J\\}", "一条普通序列同时实现所有可见点",
            "任意无限输入统一编码或可判定算法", "原 ballot 字问题",
        ):
            self.assertIn(phrase, text)
        self.assertEqual(text.count(r"\["), text.count(r"\]"))
        self.assertEqual(text.count(r"\("), text.count(r"\)"))
        law = self.primary["visible_cluster_law"]
        self.assertTrue(law["arbitrary_nonempty_ground_set"])
        self.assertTrue(law["extended_nonnegative_weights_allowed"])
        self.assertTrue(law["finite_secondary_intercept_required"])
        self.assertTrue(law["visible_cluster_set_nonempty_compact"])
        self.assertTrue(law["visible_cluster_set_contained_in_secondary_optimal_set"])
        self.assertTrue(law["visible_set_equals_union_of_all_optimal_selection_cluster_sets"])
        self.assertTrue(law["visible_set_equals_points_realized_by_convergent_optimal_nets"])
        self.assertTrue(law["single_net_converges_iff_cluster_set_is_singleton"])
        self.assertTrue(law["singleton_visible_set_iff_all_nets_have_a_common_limit"])
        self.assertTrue(law["individual_convergence_of_all_nets_does_not_force_common_limit"])
        self.assertFalse(law["metrizability_required"])
        realization = self.primary["finite_realization_law"]
        self.assertTrue(realization["arbitrary_positive_integer_arm_count"])
        self.assertTrue(realization["arbitrary_nonempty_visible_subset"])
        self.assertTrue(realization["one_ordinary_optimal_sequence_realizes_every_visible_point"])
        self.assertTrue(realization["all_actual_edges_have_size_2m"])
        self.assertFalse(realization[
            "complete_inverse_characterization_for_arbitrary_existing_models_claimed"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in (
            "finite_multi_arm_audit", "closed_pair_defect", "closed_form_certificate",
            "strict_dominance_certificate", "model_parameter_certificate",
            "cyclic_sequence_certificate", "infinite_multi_arm_audit", "build_audit",
        ):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("separately named", source)
        self.assertIn("No saved target, solver", source)

    def test_03_all_finite_multi_arm_audits(self) -> None:
        expected = {
            "system_count": 1116, "arm_hypergraph_total": 3264,
            "cross_edge_total": 2367, "product_transversal_total": 43855,
            "branch_law_check_count": 1116, "cost_additivity_check_count": 43855,
            "value_min_check_count": 3348, "finite_secondary_minimizer_total": 1138,
            "finite_late_secondary_activation_check_count": 1138, "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["system_count_by_arm_count"],
                         {"2": 100, "3": 1000, "4": 16})
        self.assertTrue(self.finite[
            "finite_visible_set_equals_secondary_optimal_set_at_a_late_time"])
        self.assertFalse(self.finite["finite_activation_exported_to_infinite_models"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])

    def test_04_explicit_crossings_phases_closed_forms_and_guards(self) -> None:
        for arm in main.ARMS:
            for index in range(7):
                crossing = main.crossing_time(arm, index)
                self.assertEqual(crossing, Fraction((1 if arm == "A" else 3)
                                                    * (1 << index)))
                left = (main.left_base(arm, index)
                        + crossing * main.left_direction(arm, index))
                self.assertEqual(left, main.right_base(index))
                self.assertEqual(main.pair_term(arm, index, crossing), left)
                self.assertEqual(main.pair_term(arm, index, crossing + 1),
                                 main.right_base(index))
        expected_values = {
            "A": {Fraction(0): Fraction(1, 2), Fraction(1, 2): Fraction(2, 3),
                  Fraction(1): Fraction(5, 6), Fraction(2): Fraction(11, 12),
                  Fraction(7): Fraction(187, 192), Fraction(16): Fraction(95, 96)},
            "B": {Fraction(0): Fraction(1, 4), Fraction(1, 2): Fraction(1, 3),
                  Fraction(1): Fraction(5, 12), Fraction(2): Fraction(7, 12),
                  Fraction(3): Fraction(3, 4), Fraction(7): Fraction(85, 96),
                  Fraction(16): Fraction(91, 96)},
        }
        for arm, values in expected_values.items():
            for time, value in values.items():
                self.assertEqual(main.closed_pair_defect(arm, time), value)
            for horizon in range(5):
                for time in (Fraction(0), Fraction(1, 2), Fraction(3)):
                    self.assertEqual(main.prefix_pair_value(arm, horizon, time),
                                     main.prefix_pair_direct(arm, horizon, time))
        self.assertEqual(main.phase_index("A", Fraction(8)), 4)
        self.assertEqual(main.phase_index("B", Fraction(2)), 0)
        self.assertEqual(main.phase_index("B", Fraction(3)), 1)
        self.assertEqual(main.phase_index("B", Fraction(7)), 2)
        with self.assertRaises(main.VerificationError):
            main.right_base(-1)
        with self.assertRaises(main.VerificationError):
            main.phase_index("A", Fraction(-1))
        with self.assertRaises(main.VerificationError):
            main.left_base("C", 0)
        with self.assertRaises(main.VerificationError):
            main.prefix_pair_direct("B", -1, Fraction(0))

    def test_05_infinite_realization_and_cyclic_sequence_certificates(self) -> None:
        certificate = main.closed_form_certificate("B", Fraction(7))
        self.assertEqual(certificate["phase"], 2)
        self.assertEqual(Fraction(certificate["pair_defect_value"]), Fraction(85, 96))
        self.assertEqual(Fraction(certificate["distance_to_limit"]), Fraction(11, 96))
        dominance = main.strict_dominance_certificate(Fraction(7))
        self.assertEqual(dominance["strict_witness_index"], 2)
        self.assertEqual(Fraction(dominance["one_term_gap_lower_bound"]), Fraction(5, 128))
        self.assertEqual(Fraction(dominance["exact_pair_defect_gap"]), Fraction(17, 192))
        model = main.model_parameter_certificate(2, 3, 2, (2,))
        self.assertEqual(Fraction(model["actual_slope"]), 3)
        self.assertEqual(Fraction(model["secondary_intercept"]), 3)
        self.assertEqual(Fraction(model["initial_value"]), Fraction(9, 4))
        self.assertEqual(Fraction(model["direction_weight_total"]), Fraction(13, 2))
        self.assertEqual(model["secondary_minimizers"], ["R_1", "R_2"])
        self.assertEqual(model["visible_cluster_points"], ["R_2"])
        self.assertEqual(model["invisible_secondary_minimizers"], ["R_1"])
        self.assertEqual(model["all_actual_edges_have_size"], 4)
        self.assertTrue(model["all_late_optimal_nets_have_a_common_limit"])
        multiple = main.model_parameter_certificate(Fraction(1, 2), Fraction(5, 7),
                                                     3, (1, 3))
        self.assertEqual(multiple["secondary_minimizer_count"], 3)
        self.assertEqual(multiple["visible_cluster_point_count"], 2)
        self.assertEqual(multiple["hidden_arms"], [2])
        self.assertEqual(multiple["all_actual_edges_have_size"], 6)
        self.assertIsNone(multiple["common_limit_for_all_late_optimal_nets"])
        cycle = main.cyclic_sequence_certificate(3, (1, 3))
        self.assertEqual(cycle["cluster_points"], ["R_1", "R_3"])
        self.assertEqual(cycle["subsequence_certificate_count"], 2)
        self.assertFalse(cycle["sequence_converges"])
        self.assertEqual(cycle["subsequences"][0]["sampled_times"], [1, 3, 5, 7])
        self.assertEqual(cycle["subsequences"][1]["sampled_times"], [2, 4, 6, 8])
        self.assertEqual(self.infinite["closed_form_certificate_count"], 26)
        self.assertEqual(self.infinite["geometric_tail_identity_check_count"], 78)
        self.assertEqual(self.infinite["residual_band_check_count"], 19)
        self.assertEqual(self.infinite["prefix_direct_check_count"], 60)
        self.assertEqual(self.infinite["canonical_optimal_choice_check_count"], 185)
        self.assertEqual(self.infinite["strict_dominance_certificate_count"], 13)
        self.assertEqual(self.infinite["termwise_order_check_count"], 98)
        self.assertEqual(self.infinite["parameter_certificate_count"], 6)
        self.assertEqual(self.infinite["parameter_value_check_count"], 24)
        self.assertEqual(self.infinite["cyclic_sequence_certificate_count"], 6)
        self.assertEqual(self.infinite["cyclic_subsequence_certificate_count"], 13)
        self.assertEqual(self.infinite["cyclic_subsequence_optimal_choice_check_count"], 177)
        self.assertEqual(self.infinite["late_coordinate_certificate_count"], 10)
        self.assertFalse(self.infinite["infinite_sets_enumerated"])
        for bad in ((), (2, 1), (0,), (4,)):
            with self.assertRaises(main.VerificationError):
                main.model_parameter_certificate(0, 1, 3, bad)
        with self.assertRaises(main.VerificationError):
            main.model_parameter_certificate(0, 0, 1, (1,))

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        source = READONLY.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imports = set()
        for node in tree.body:
            if isinstance(node, ast.Import):
                imports.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imports.add(node.module)
        self.assertFalse(any(name.startswith("typeb") for name in imports))
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))
        self.assertIn("Combination-based enumeration", source)
        self.assertIn("left/right products", source)
        self.assertIn("independent geometric-tail arithmetic", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_secondary_visible_cluster",
                          "--audit-json"],
                prefix + [str(READONLY), "--audit-json"],
            ]
            for command in commands:
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True, text=True)
                outputs.append(json.loads(completed.stdout)["result"])
        self.assertTrue(all(result == self.primary for result in outputs))
        if WITNESS.exists():
            self.assertEqual(main.verify_witness()["status"], "verified")
            self.assertEqual(readonly.verify_witness()["status"], "verified")

    def test_08_unique_witness_registry_and_frozen_predecessor(self) -> None:
        frozen = {
            ROUND059_MODULE: "4f92ab29cd53147f6e850f8629537a87d86165fdee69aa793d7811f73ef65e08",
            ROUND059_READONLY: "9238c69097b13cadec1031a51a8b25381c5e80b7e23306b143983253adbce9e7",
            ROUND059_THEOREM: "353494508b6faff6b576a3338292136a00e8a8f82a262259584637041c5072ae",
            ROUND059_RECORD: "199adedc8a2d3f99213fac0de9736d1a1713105d74bc5306a3dc2c2a3a3c0688",
        }
        for path, expected in frozen.items():
            self.assertEqual(sha256(path), expected)
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 60)
        self.assertEqual(payload["claim_ids"], ["B01-T161", "B01-T162"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T161", "B01-T162"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第061轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第060轮", branch_readme)
            self.assertIn("第060轮", outcomes)
            self.assertIn("第060轮", reproduction)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        for path in (THEOREM, RECORD, ROOT / "分支01/README.md",
                     ROOT / "分支01/成果.md", ROOT / "分支01/复现.md"):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("\x00", text)
            for target in re.findall(r"\[[^]]+\]\(([^)]+)\)", text):
                candidate = target.split("#")[0]
                is_local_document = (candidate.endswith((".md", ".yaml", ".json", ".py"))
                                     or "/" in candidate)
                if ("://" not in target and candidate and not target.startswith("#")
                        and is_local_document):
                    self.assertTrue((path.parent / candidate).resolve().exists(),
                                    (path, target))


if __name__ == "__main__":
    unittest.main()
