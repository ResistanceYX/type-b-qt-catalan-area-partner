"""Round 054 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_finite_core_piecewise_value as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_finite_core_piecewise_value.py"
READONLY = ROOT / "测试/只读分支01第054轮有限核心分段值验证.py"
THEOREM = ROOT / "文档/分支01/定理/有限本质基的有限核心与最优值分段线性.md"
WITNESS = ROOT / "见证/运输/branch01-finite-core-piecewise-value.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第054轮-2026-12-13.md"
ROUND053_MODULE = ROOT / "src/typeb/transport/branch01_essential_gap_semicontinuity.py"
ROUND053_READONLY = ROOT / "测试/只读分支01第053轮有限本质基截断验证.py"
ROUND053_THEOREM = ROOT / "文档/分支01/定理/有限本质基的最优解截断半连续性.md"
ROUND053_RECORD = ROOT / "思维过程/分支01/第053轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-essential-gap-semicontinuity.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_054", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round054FiniteCorePiecewiseValueTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_core_piecewise_audit"]
        cls.symbolic = cls.primary["symbolic_accumulating_kink_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "每条实际边非空且有限", "有限本质基",
            "有限 Sperner 反链", "有限分段线性", "零权扩张",
            "有限最优核心", "双侧 admissible", "无限多个真实折点",
            "右导数有限", "不替代", "不被声称为每个单独模型",
        ):
            self.assertIn(phrase, text)
        self.assertEqual(text.count(r"\["), text.count(r"\]"))
        self.assertEqual(text.count(r"\("), text.count(r"\)"))
        theorem = self.primary["finite_core_piecewise_theorem"]
        self.assertTrue(theorem["arbitrary_nonempty_ground_set"])
        self.assertTrue(theorem["finite_minimal_transversal_basis_supported_on_finite_union"])
        self.assertTrue(theorem["sperner_bound_for_core_basis"])
        self.assertTrue(theorem["optimal_value_is_finite_minimum_of_core_linear_forms"])
        self.assertTrue(theorem[
            "all_optimal_solutions_are_zero_weight_expansions_of_finite_optimal_cores"])
        self.assertTrue(theorem[
            "two_sided_derivative_iff_direction_constant_on_finite_optimal_cores"])
        self.assertFalse(theorem["uniform_algorithm_for_arbitrary_infinite_inputs_claimed"])
        boundary = self.primary["infinite_accumulating_kink_boundary"]
        self.assertTrue(boundary["all_actual_edges_have_size_two"])
        self.assertTrue(boundary["base_weights_and_direction_are_ell_one"])
        self.assertTrue(boundary["infinitely_many_genuine_breakpoints_accumulate_at_zero"])
        self.assertTrue(boundary["base_right_derivative_is_finite"])
        self.assertFalse(boundary[
            "finite_piecewise_linear_representation_survives_without_finite_essential_basis"])
        self.assertFalse(self.primary["scope"][
            "finite_essential_basis_claimed_necessary_for_every_individual_model"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("construct_minimal_transversal_cores",
                     "accumulating_kink_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("separately named audits", source)
        self.assertIn("No saved target, solver", source)

    def test_03_all_finite_core_piecewise_audits(self) -> None:
        expected = {
            "hypergraph_count": 138,
            "empty_essential_basis_hypergraph_count": 3,
            "redundant_edge_hypergraph_count": 112,
            "core_basis_total": 181,
            "maximum_core_basis_size": 3,
            "sperner_bound_check_count": 138,
            "weighted_instance_count": 3534,
            "finite_core_value_check_count": 3534,
            "optimal_zero_closure_check_count": 3534,
            "optimal_core_total": 3888,
            "maximum_optimal_core_count": 3,
            "optimal_minimizer_total": 5140,
            "direction_pair_count": 93978,
            "right_core_minimum_check_count": 93978,
            "zero_expansion_maximum_check_count": 93978,
            "perturbed_affine_value_check_count": 93978,
            "bilateral_direction_count": 27948,
            "bilateral_core_maximum_check_count": 27948,
            "bilateral_smooth_direction_count": 26128,
            "bilateral_kink_direction_count": 1820,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["universe_sizes"], [1, 2, 3])
        self.assertEqual(self.finite["weights_and_directions_audited"], [0, 1, 2])
        self.assertEqual(self.finite["positive_secant"], "1/7")
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])
        self.assertEqual(self.finite["bilateral_smooth_direction_count"]
                         + self.finite["bilateral_kink_direction_count"], 27948)

    def test_04_parameterized_accumulating_kink_certificates(self) -> None:
        self.assertEqual(self.symbolic["phase_certificate_count"], 5)
        self.assertEqual(self.symbolic["maximum_audited_phase_index"], 5)
        q, index = Fraction(7, 5), 6
        row = main.accumulating_kink_certificate(q, index)
        slope = sum((q ** (-n) for n in range(index)), Fraction(0))
        self.assertEqual(Fraction(row["right_phase_slope"]), slope)
        self.assertEqual(Fraction(row["left_phase_slope"]), slope + q ** (-index))
        self.assertEqual(Fraction(row["strict_slope_jump"]), q ** (-index))
        self.assertEqual(Fraction(row["breakpoint"]), q ** (-index))
        self.assertEqual(Fraction(row["base_right_derivative"]), q / (q - 1))
        lower = q ** (-index)
        self.assertEqual(main.phase_affine_value(q, index, lower),
                         main.phase_affine_value(q, index + 1, lower))
        time = Fraction(row["audited_time"])
        base = q / (q - 1)
        second = q ** 2 / (q ** 2 - 1)
        direct = ((1 + time) * slope + base * q ** (-index)
                  + second * q ** (-2 * index))
        self.assertEqual(Fraction(row["audited_value"]), direct)
        self.assertTrue(row["breakpoints_accumulate_at_zero"])
        self.assertFalse(row["finite_affine_representation_near_zero"])
        self.assertFalse(row["infinite_sets_enumerated"])
        for parameters in ((Fraction(1), 1), (Fraction(2), 0),
                           (Fraction(2), True), (Fraction(1, 2), 2)):
            with self.assertRaises(main.VerificationError):
                main.accumulating_kink_certificate(*parameters)
        with self.assertRaises(main.VerificationError):
            main.phase_affine_value(Fraction(2), 2, Fraction(1, 100))

    def test_05_direct_finite_core_and_zero_expansion_examples(self) -> None:
        state = main.finite_core_structure(3, ((0, 1),), (1, 1, 0))
        self.assertEqual(state["essential"], ((0, 1),))
        self.assertEqual(state["cores"], ((0,), (1,)))
        self.assertEqual(state["optimal_cores"], ((0,), (1,)))
        self.assertEqual(state["optimum"], 0 + 1)
        self.assertEqual(set(state["minimizers"]),
                         {(0,), (1,), (0, 2), (1, 2)})
        direction = (1, 2, 3)
        full = [main.direct_cost(selected, direction)
                for selected in state["minimizers"]]
        cores = [main.direct_cost(core, direction)
                 for core in state["optimal_cores"]]
        maximal = [tuple(sorted(set(core).union(state["zero"])))
                   for core in state["optimal_cores"]]
        self.assertEqual((min(full), min(cores)), (1, 1))
        self.assertEqual(max(full), 5)
        self.assertEqual(max(full), max(main.direct_cost(core, direction)
                                        for core in maximal))
        bilateral = (1, 2, 0)
        full_left = [main.direct_cost(selected, bilateral)
                     for selected in state["minimizers"]]
        core_left = [main.direct_cost(core, bilateral)
                     for core in state["optimal_cores"]]
        self.assertEqual((min(core_left), max(core_left), max(full_left)), (1, 2, 2))
        smooth = (1, 1, 0)
        self.assertEqual(len({main.direct_cost(core, smooth)
                              for core in state["optimal_cores"]}), 1)
        empty = main.finite_core_structure(2, (), (0, 0))
        self.assertEqual(empty["cores"], ((),))
        self.assertEqual(len(empty["minimizers"]), 4)
        self.assertEqual(max(main.direct_cost(selected, (2, 3))
                             for selected in empty["minimizers"]), 5)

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
        self.assertIn("Direct proper-subset", source)
        self.assertIn("closed-form geometric", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_finite_core_piecewise_value",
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
        self.assertEqual(sha256(ROUND053_MODULE),
                         "9fa2bd83512074a34b5afe2bd9ebedcfb0fa36770ef82259e518d3e51efab7b8")
        self.assertEqual(sha256(ROUND053_READONLY),
                         "5e1b11935118f3501cbfcdf76a78664b62cf19b2e55d022ed95135072d2c5db0")
        self.assertEqual(sha256(ROUND053_THEOREM),
                         "4d6def65e4546cab3fca4347268b521632723879ac5ec76f22ce150b540443d7")
        self.assertEqual(sha256(ROUND053_RECORD),
                         "2b3270cc51c4309f223cade9eb5d731412d3c04a53159f5ea4c4209e2df3c9d0")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 54)
        self.assertEqual(payload["claim_ids"], ["B01-T149", "B01-T150"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T149", "B01-T150"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第055轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第054轮", branch_readme)
            self.assertIn("第054轮", outcomes)
            self.assertIn("第054轮", reproduction)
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
