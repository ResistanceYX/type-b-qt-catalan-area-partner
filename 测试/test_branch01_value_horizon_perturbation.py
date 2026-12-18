"""Round 051 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_value_horizon_perturbation as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_value_horizon_perturbation.py"
READONLY = ROOT / "测试/只读分支01第051轮最优值截断扰动验证.py"
THEOREM = ROOT / "文档/分支01/定理/计时横超最优值截断的权重扰动.md"
WITNESS = ROOT / "见证/运输/branch01-value-horizon-perturbation.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第051轮-2026-12-13.md"
ROUND050_MODULE = ROOT / "src/typeb/transport/branch01_transversal_directional_derivative.py"
ROUND050_READONLY = ROOT / "测试/只读分支01第050轮横超方向导数验证.py"
ROUND050_THEOREM = ROOT / "文档/分支01/定理/有限边横超最优值的方向导数.md"
ROUND050_RECORD = ROOT / "思维过程/分支01/第050轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-transversal-directional-derivative.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_051", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round051ValueHorizonPerturbationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_perturbation_audit"]
        cls.jumps = cls.primary["symbolic_jump_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "每条实际边非空且有限", "晚阻断低成本见证",
            "下半连续性", "无限端连续性", "正成本间隙", "充分条件",
            "不声称它必要", "不提前声称最优解集截断", "任意有限跳跃",
            "有限变无限", "所有边都是单点边", "不替代它们",
        ):
            self.assertIn(phrase, text)
        stability = self.primary["one_sided_stability_theorem"]
        self.assertTrue(stability["arbitrary_nonempty_ground_set"])
        self.assertTrue(stability["beta_and_value_horizon_lower_semicontinuous"])
        self.assertTrue(stability[
            "infinite_base_beta_forces_perturbed_beta_to_infinity"])
        self.assertTrue(stability["positive_first_stable_prefix_gap_gives_local_constancy"])
        self.assertFalse(stability["positive_gap_claimed_necessary"])
        self.assertFalse(stability["optimal_value_continuity_implies_horizon_continuity"])
        self.assertFalse(self.primary["scope"]["optimal_set_horizon_stability_classified"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("strict_neighborhood_bound", "finite_delay_certificate",
                     "infinite_delay_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("All finite enumerations are audit-only", source)
        self.assertIn("No saved target, solver, witness fitting", source)

    def test_03_all_finite_perturbation_audits(self) -> None:
        expected = {
            "presentation_count": 520,
            "base_direction_pair_count": 41544,
            "late_witness_direction_pair_count": 17622,
            "late_witness_check_count": 30336,
            "late_witness_prefix_value_check_count": 23964,
            "late_witness_denominator_max": 9,
            "strict_gap_pair_count": 684,
            "zero_gap_pair_count": 7920,
            "full_prefix_pair_count": 32940,
            "strict_gap_local_constancy_check_count": 684,
            "full_prefix_constancy_check_count": 32940,
            "value_lipschitz_check_count": 23964,
            "direct_state_build_count": 62220,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["base_horizon_distribution"],
                         {"1": 23922, "2": 11280, "3": 6342})
        self.assertEqual(self.finite["strict_gap_pair_count"]
                         + self.finite["zero_gap_pair_count"]
                         + self.finite["full_prefix_pair_count"], 41544)
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])

    def test_04_parameterized_finite_and_infinite_jump_certificates(self) -> None:
        self.assertEqual(self.jumps["finite_jump_certificate_count"], 4)
        self.assertEqual(self.jumps["finite_jump_prefix_row_count"], 15)
        self.assertEqual(self.jumps["infinite_jump_certificate_count"], 3)
        self.assertEqual(self.jumps["infinite_jump_prefix_row_count"], 11)
        finite = main.finite_delay_certificate(
            2, 5, Fraction(3, 2), Fraction(2))
        self.assertEqual(finite["base_beta"], 2)
        self.assertEqual(finite["perturbed_beta"], 5)
        self.assertEqual(Fraction(finite["ell_one_distance"]), 2)
        self.assertEqual(Fraction(finite["base_value"]), Fraction(3, 2))
        self.assertEqual(Fraction(finite["perturbed_value"]), Fraction(7, 2))
        infinite = main.infinite_delay_certificate(
            2, Fraction(3, 2), Fraction(1, 4), (1, 3, 4, 7))
        self.assertEqual(infinite["base_beta"], 2)
        self.assertEqual(infinite["perturbed_beta"], "infinity")
        row = next(row for row in infinite["rows"] if row["horizon"] == 4)
        self.assertEqual(Fraction(row["strict_tail_gap"]), Fraction(1, 8))
        self.assertEqual(Fraction(row["perturbed_early_value"]), Fraction(13, 8))
        self.assertFalse(row["perturbed_exact"])
        self.assertFalse(infinite["infinite_set_enumerated"])
        self.assertEqual(main.strict_neighborhood_bound(Fraction(3), Fraction(2)),
                         Fraction(3, 4))
        self.assertIsNone(main.strict_neighborhood_bound(Fraction(3), Fraction(0)))
        for parameters in ((-1, 2, Fraction(1), Fraction(1)),
                           (2, 2, Fraction(1), Fraction(1)),
                           (1, 2, Fraction(0), Fraction(1)),
                           (1, 2, Fraction(1), Fraction(0))):
            with self.assertRaises(main.VerificationError):
                main.finite_delay_certificate(*parameters)
        with self.assertRaises(main.VerificationError):
            main.infinite_delay_certificate(1, Fraction(1), Fraction(1), (0,))
        with self.assertRaises(main.VerificationError):
            main.infinite_delay_certificate(1, Fraction(1), Fraction(1), (2, 1))

    def test_05_direct_single_point_chain_example(self) -> None:
        universe = (0, 1, 2)
        candidates = tuple(sorted(main.dual.mask_subsets(universe),
                                  key=lambda edge: (len(edge), edge)))
        timed = ((0, ((0,),)), (1, ((1,),)), (2, ((2,),)))
        _, _, first, _, _ = main.horizon.timed_data(universe, timed)
        global_families = tuple(candidate for candidate in candidates
                                if main.dual.hits_every_edge(candidate, tuple(first)))
        self.assertEqual(global_families, ((0, 1, 2),))
        base_weights = {0: Fraction(0), 1: Fraction(2), 2: Fraction(0)}
        perturbed_weights = {0: Fraction(0), 1: Fraction(2), 2: Fraction(1, 2)}
        base = main.finite_state(candidates, first, global_families, base_weights)
        perturbed = main.finite_state(candidates, first, global_families, perturbed_weights)
        self.assertEqual(base["optimum"], 2)
        self.assertEqual(base["beta"], 1)
        self.assertEqual([base["early_values"][value] for value in (1, 2, 3)],
                         [0, 2, 2])
        self.assertEqual(perturbed["optimum"], Fraction(5, 2))
        self.assertEqual(perturbed["beta"], 2)
        self.assertEqual([perturbed["early_values"][value] for value in (1, 2, 3)],
                         [0, 2, Fraction(5, 2)])
        self.assertEqual(perturbed["blocking"][(0, 1)], 2)
        self.assertLess(perturbed["costs"][(0, 1)], perturbed["optimum"])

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
        self.assertIn("Independent bit-product", source)
        self.assertIn("independent direct prefix minima", source)
        self.assertIn("no infinite enumeration", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_value_horizon_perturbation",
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
        self.assertEqual(sha256(ROUND050_MODULE),
                         "d5787f80d506eb59944a6940a41b5f7aecdeda344cd49bc13cc5049d53979d88")
        self.assertEqual(sha256(ROUND050_READONLY),
                         "2455460a31b49999c5e5e2aba42650afa582c97805e7f036df7a8403cdfd8b98")
        self.assertEqual(sha256(ROUND050_THEOREM),
                         "530701ea29e0e788359c73a1f58915e27439f063efc4e90d5ea80ff7376ecca9")
        self.assertEqual(sha256(ROUND050_RECORD),
                         "3b99e213cbfabd17ef10700dcc19da5b513d5f123ab69ed8c0ea80d10ce3b3ad")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        self.assertTrue(WITNESS.is_file())
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 51)
        self.assertEqual(payload["claim_ids"], ["B01-T143", "B01-T144"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T143", "B01-T144"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第052轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第051轮", branch_readme)
        self.assertIn("第051轮", outcomes)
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
