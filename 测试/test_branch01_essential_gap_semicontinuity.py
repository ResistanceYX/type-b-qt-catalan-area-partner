"""Round 053 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_essential_gap_semicontinuity as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_essential_gap_semicontinuity.py"
READONLY = ROOT / "测试/只读分支01第053轮有限本质基截断验证.py"
THEOREM = ROOT / "文档/分支01/定理/有限本质基的最优解截断半连续性.md"
WITNESS = ROOT / "见证/运输/branch01-essential-gap-semicontinuity.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第053轮-2026-12-13.md"
ROUND052_MODULE = ROOT / "src/typeb/transport/branch01_optimal_set_horizon_perturbation.py"
ROUND052_READONLY = ROOT / "测试/只读分支01第052轮最优解截断扰动验证.py"
ROUND052_THEOREM = ROOT / "文档/分支01/定理/最优解截断的权重扰动与等成本见证.md"
ROUND052_RECORD = ROOT / "思维过程/分支01/第052轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-optimal-set-horizon-perturbation.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_053", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round053EssentialGapSemicontinuityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_essential_gap_audit"]
        cls.drops = cls.primary["symbolic_downward_jump_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "每条实际边非空且有限", "有限本质基",
            "既闭又开", "紧集", "达到下确界", "上半连续性",
            "否定下半连续性", "空本质基", "不声称它有限",
            "任意正实数", "首次时点不必早于其超边", "不替代",
        ):
            self.assertIn(phrase, text)
        theorem = self.primary["finite_essential_basis_theorem"]
        self.assertTrue(theorem["arbitrary_nonempty_ground_set"])
        self.assertTrue(theorem["global_transversal_family_clopen"])
        self.assertTrue(theorem["late_family_is_compact"])
        self.assertTrue(theorem["nonempty_late_gap_is_attained_and_strictly_positive"])
        self.assertTrue(theorem["infinite_attained_gap_allowed"])
        self.assertTrue(theorem["gamma_upper_semicontinuous"])
        self.assertTrue(theorem["optimal_set_horizon_upper_semicontinuous"])
        self.assertTrue(theorem["zero_base_gamma_gives_local_constancy"])
        self.assertFalse(theorem["lower_semicontinuity_claimed"])
        self.assertFalse(theorem["positive_gap_claimed_necessary"])
        boundary = self.primary["two_point_downward_jump_boundary"]
        self.assertTrue(boundary["base_late_family_empty_and_gap_infinite"])
        self.assertTrue(boundary["lower_semicontinuity_fails"])
        self.assertTrue(boundary["full_horizon_remains_fixed"])
        self.assertFalse(self.primary["scope"][
            "essential_kernel_preserves_all_first_blocking_times"])
        self.assertFalse(self.primary["scope"][
            "complete_optimal_set_horizon_stability_classification"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("finite_essential_gap_audit", "finite_drop_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("separately named audits", source)
        self.assertIn("No saved target, solver, witness fitting", source)

    def test_03_all_finite_essential_gap_audits(self) -> None:
        expected = {
            "presentation_count": 520,
            "empty_essential_basis_presentation_count": 2,
            "finite_essential_basis_check_count": 520,
            "essential_global_equivalence_check_count": 2064,
            "weighted_instance_count": 4632,
            "early_late_identity_check_count": 4632,
            "late_candidate_membership_check_count": 84,
            "late_gap_positivity_check_count": 84,
            "positive_gap_instance_count": 84,
            "empty_late_family_instance_count": 4548,
            "late_gap_attainment_check_count": 84,
            "gamma_bounded_by_essential_horizon_check_count": 4632,
            "minimum_nonempty_gap": "1",
            "maximum_nonempty_gap": "2",
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["optimal_horizon_distribution"],
                         {"1": 1860, "2": 1716, "3": 1056})
        self.assertEqual(self.finite["positive_gap_instance_count"]
                         + self.finite["empty_late_family_instance_count"], 4632)
        self.assertFalse(self.finite["direction_space_rerun"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])

    def test_04_parameterized_two_point_drop_certificates(self) -> None:
        self.assertEqual(self.drops["two_point_certificate_count"], 4)
        self.assertEqual(self.drops["displayed_candidate_row_count"], 16)
        self.assertEqual(self.drops["finite_downward_jump_certificate_count"], 4)
        self.assertEqual(self.drops["maximum_audited_gamma_drop"], 9)
        certificate = main.finite_drop_certificate(7, Fraction(1, 5))
        base = certificate["base_zero_weights"]
        perturbed = certificate["positive_y_perturbation"]
        self.assertEqual((base["gamma"], perturbed["gamma"]), (7, 0))
        self.assertEqual((base["optimal_set_horizon"],
                          perturbed["optimal_set_horizon"]), (8, 1))
        self.assertEqual(base["late_cost_gap"], "infinity")
        self.assertEqual(certificate["essential_basis_cardinality"], 1)
        self.assertEqual(Fraction(certificate["ell_one_distance"]), Fraction(1, 5))
        self.assertEqual((base["full_horizon"], perturbed["full_horizon"]), (8, 8))
        self.assertEqual((base["beta"], perturbed["beta"]), (0, 0))
        rows = {row["candidate"]: row for row in certificate["rows"]}
        self.assertEqual(rows["{y}"]["blocking_time"], 7)
        self.assertEqual(rows["{y}"]["base_cost"], "0")
        self.assertEqual(rows["{y}"]["perturbed_cost"], "1/5")
        self.assertTrue(rows["{y}"]["base_optimal_level_non_global"])
        self.assertFalse(rows["{y}"]["perturbed_optimal_level_non_global"])
        self.assertEqual(rows["empty"]["blocking_time"], 0)
        self.assertTrue(rows["empty"]["perturbed_optimal_level_non_global"])
        self.assertTrue(rows["{x}"]["base_global_minimizer"])
        self.assertTrue(rows["{x}"]["perturbed_global_minimizer"])
        self.assertTrue(rows["{x,y}"]["base_global_minimizer"])
        self.assertFalse(rows["{x,y}"]["perturbed_global_minimizer"])
        self.assertFalse(certificate["finite_model_searched_for_target"])
        for parameters in ((0, Fraction(1)), (True, Fraction(1)),
                           (1, Fraction(0)), (1, Fraction(-1, 2))):
            with self.assertRaises(main.VerificationError):
                main.finite_drop_certificate(*parameters)

    def test_05_direct_positive_gap_and_empty_late_examples(self) -> None:
        # Pair at time zero, singleton {x} at time one; w(x)=0,w(y)=1.
        # The empty set gives gamma=0, while {y} is the unique late candidate
        # at the first stable prefix and has attained gap one.
        universe = (1, 2)
        timed = ((0, ((1, 2),)), (1, ((1,),)))
        essential, _, first, _, tau = main.horizon.timed_data(universe, timed)
        candidates = ((), (2,), (1,), (1, 2))
        global_families = tuple(candidate for candidate in candidates
                                if main.dual.hits_every_edge(candidate, tuple(first)))
        state = main.finite_state(candidates, first, global_families,
                                  {1: Fraction(0), 2: Fraction(1)})
        self.assertEqual((essential, tau), (((1,),), 1))
        self.assertEqual((state["optimum"], state["beta"], state["gamma"]),
                         (0, 0, 0))
        late = tuple(candidate for candidate, order in state["blocking"].items()
                     if order >= state["gamma"] + 1)
        self.assertEqual(late, ((2,),))
        self.assertEqual(state["costs"][(2,)] - state["optimum"], 1)
        empty = main.finite_drop_certificate(3, Fraction(1, 100))
        self.assertEqual(empty["base_zero_weights"]["late_candidate_family"], "empty")
        self.assertEqual(empty["base_zero_weights"]["late_cost_gap"], "infinity")
        self.assertEqual(empty["base_zero_weights"]["gamma"], 3)
        self.assertEqual(empty["positive_y_perturbation"]["gamma"], 0)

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
        self.assertIn("inclusion-minimal edge extraction", source)
        self.assertIn("early-minus-global", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_essential_gap_semicontinuity",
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
        self.assertEqual(sha256(ROUND052_MODULE),
                         "48707601aa2f105052ee4af9ad0490f365e83d0440158dc5d470b255e0d36991")
        self.assertEqual(sha256(ROUND052_READONLY),
                         "030c596d5c27fc6d27a3eec6e2c76d9e736a96b7810ed97697111c0fadc6ebcd")
        self.assertEqual(sha256(ROUND052_THEOREM),
                         "4b0173ef101dc6197e5da4bc445fef0d74321b3173df0d66dff6c8ecb508882e")
        self.assertEqual(sha256(ROUND052_RECORD),
                         "f8d0b362ead9443f3a93e768f8830a1aa9ee61f3a7725603d9d3e2a87bc73ae7")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 53)
        self.assertEqual(payload["claim_ids"], ["B01-T147", "B01-T148"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T147", "B01-T148"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第054轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第053轮", branch_readme)
            self.assertIn("第053轮", outcomes)
            self.assertIn("第053轮", reproduction)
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
