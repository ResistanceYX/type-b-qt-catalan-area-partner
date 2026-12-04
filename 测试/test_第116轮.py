#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_diagonal_lift as adl
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四对角提升强制性.json"
VERIFIER = ROOT / "测试" / "只读面积四对角提升强制性验证.py"
HASH = "5f52f50dbd2e1c1bc0d36a778d24ae5254f923cec0809211b902f3e6f7a47770"
OLD111 = ROOT / "见证" / "行运动" / "面积四结构三层扇.json"
OLD111_HASH = "95d67462be41f61fc3bbe81f5d6531b2df215922920113624c01d9ebda2fe1cc"
OLD115 = ROOT / "见证" / "行运动" / "面积四类型分层截止障碍.json"
OLD115_HASH = "5830b4156356400d9e84bdf48b7428509add734bd1c2d009eafdd124623bf87c"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def independent_cells(word: str) -> frozenset[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            cap = y if y < n else 2 * n - y
            cells.update((i, y) for i in range(x, cap))
            y += 1
        else:
            x += 1
    return frozenset(cells)


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_diagonal_lift", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round116Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = adl.build_analysis()

    def test_01_hash_isolation_negative_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 122564)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "actual_targets_vertically_stable_proved",
                    "actual_one_per_layer_assignment_proved",
                    "actual_individual_target_exponents_proved",
                    "stable_three_fan_rule_proved", "Z_n_equals_one_proved",
                    "C002_proved", "natural_area_partner_constructed",
                    "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for key in ("partition_vertical_lift_proved", "actual_path_closed_forms_proved",
                    "actual_path_suffix_lift_proved", "fixed_four_cell_area_ideal_proved",
                    "layer_rule_forced_under_two_explicit_premises"):
            self.assertTrue(metadata[key], key)
        self.assertEqual(digest(OLD111), OLD111_HASH)
        self.assertEqual(digest(OLD115), OLD115_HASH)

    def test_02_padded_zero_row_and_fixed_r_partition_lift(self) -> None:
        for n in range(3, 41):
            for r in range(3, n + 1):
                padded = adl.padded_target(n, r)
                self.assertEqual(len(padded), n)
                self.assertEqual(sum(padded), n * n - 4)
                self.assertEqual(padded[-1] == 0, r == n)
                lifted = tuple(x + 2 for x in padded) + (1,)
                self.assertEqual(adl.vertical_partition(n, r), lifted)
                self.assertEqual(lifted, asf.j2_target(n + 1, r))
                self.assertEqual(sum(lifted), (n + 1) ** 2 - 4)
        self.assertEqual(adl.padded_target(3, 3), (3, 2, 0))
        self.assertEqual(adl.vertical_partition(3, 3), (5, 4, 2, 1))
        self.assertEqual(adl.vertical_partition(4, 4), (7, 6, 5, 2, 1))

    def test_03_closed_path_words_and_inverse_construction(self) -> None:
        expected = {(3, 3): "NNNEEN", (4, 3): "NNNEENEE",
                    (4, 4): "NNNEEENN", (5, 3): "NNNEENEENE",
                    (5, 4): "NNNEEENNEE", (5, 5): "NNNEEENENN"}
        for (n, r), word in expected.items():
            self.assertEqual(adl.word_formula(n, r), word)
            self.assertEqual(adl.closed_word(n, r), word)
        for n in range(3, 16):
            for r in range(3, n + 1):
                word = adl.closed_word(n, r)
                self.assertEqual(word, gsp.path_from_partition(n, asf.j2_target(n, r)))
                self.assertEqual(len(word), 2 * n)

    def test_04_fixed_four_cell_area_ideal_and_path_label(self) -> None:
        for n in range(3, 16):
            for r in range(3, n + 1):
                word = adl.word_formula(n, r)
                cells = independent_cells(word)
                wanted = frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
                self.assertEqual(cells, wanted)
                self.assertEqual(cells, research.path_cells(word))
                self.assertEqual(research.area(word), 4)
                self.assertEqual(gsp.root_filter_partition(n, word), asf.j2_target(n, r))
                self.assertEqual(sum(asf.j2_target(n, r)), n * n - 4)

    def test_05_uniform_path_suffix_lift_has_no_base_exception(self) -> None:
        for n in range(3, 101):
            for r in range(3, n + 1):
                word = adl.word_formula(n, r)
                suffix = "EE" if r == n else "NE"
                self.assertEqual(adl.path_lift_suffix(n, r), suffix)
                self.assertEqual(word + suffix, adl.word_formula(n + 1, r))
        self.assertEqual(adl.word_formula(3, 3) + "EE", adl.word_formula(4, 3))
        self.assertNotEqual(adl.word_formula(3, 3) + "EE", adl.word_formula(4, 4))
        self.assertFalse(self.rebuilt["summary"]["path_lift_base_exception"])

    def test_06_conditional_exponent_defect_and_vertical_increments(self) -> None:
        for n in range(3, 81):
            for r in range(3, n + 1):
                k = adl.conditional_layer(r)
                s = adl.conditional_exponent(n, r)
                d = adl.conditional_defect(n, r)
                self.assertEqual(k, r - 2)
                self.assertEqual(s, n * n - 2 * n - 2 * (k - 1))
                self.assertEqual(d, n + r - 5)
                self.assertEqual((n * n - 4 - s) // 2, d)
                self.assertEqual(adl.conditional_exponent(n + 1, r) - s, 2 * n - 1)
                self.assertEqual(adl.conditional_defect(n + 1, r) - d, 1)
        self.assertEqual((adl.conditional_exponent(3, 3), adl.conditional_defect(3, 3)), (3, 1))

    def test_07_two_premises_force_the_canonical_layer_by_induction(self) -> None:
        certificate = self.rebuilt["forcing_certificate"]
        self.assertEqual(certificate["base"], {"n": 3, "only_row": 3, "only_layer": 1})
        self.assertEqual(len(certificate["induction_steps"]), 77)
        for step in certificate["induction_steps"]:
            n = step["from_order"]
            self.assertEqual(step["to_order"], n + 1)
            self.assertEqual(step["old_occupied_layer_range"], [1, n - 2])
            self.assertEqual(step["only_remaining_layer"], n - 1)
            self.assertEqual(step["forced_rule_value"], step["new_row"] - 2)
        for n in range(3, 101):
            self.assertEqual(adl.canonical_layers(n), tuple(range(1, n - 1)))
        self.assertFalse(certificate["actual_target_assignment_satisfies_the_premises_proved"])

    def test_08_each_forcing_premise_has_a_formal_countermodel(self) -> None:
        alternatives = self.rebuilt["forcing_certificate"]["premise_sharpness_models"]
        self.assertEqual([row["kind"] for row in alternatives],
                         ["vertical_only_constant", "bijection_only_reversal"])
        self.assertTrue(alternatives[0]["vertical_stable"])
        self.assertFalse(alternatives[0]["one_per_layer_bijection"])
        self.assertFalse(alternatives[1]["vertical_stable"])
        self.assertTrue(alternatives[1]["one_per_layer_bijection"])
        for n in range(3, 31):
            constant = [adl.alternative_layer(n, r, "vertical_only_constant")
                        for r in range(3, n + 1)]
            reversal = [adl.alternative_layer(n, r, "bijection_only_reversal")
                        for r in range(3, n + 1)]
            self.assertEqual(constant, [1] * (n - 2))
            self.assertEqual(sorted(reversal), list(range(1, n - 1)))
        self.assertEqual(adl.alternative_layer(3, 3, "bijection_only_reversal"), 1)
        self.assertEqual(adl.alternative_layer(4, 3, "bijection_only_reversal"), 2)

    def test_09_witness_ranges_and_representative_records(self) -> None:
        summary = self.rebuilt["summary"]
        self.assertEqual(summary["detailed_orders"], 18)
        self.assertEqual(summary["detailed_target_records"], 171)
        self.assertEqual(summary["formula_only_orders"], 80)
        self.assertEqual(summary["all_geometry_targets_checked"], 4851)
        detailed = self.rebuilt["detailed_orders"]
        self.assertEqual([row["n"] for row in detailed], list(range(3, 21)))
        self.assertTrue(all(record["area"] == 4 and record["inverse_path_and_path_label_checked"]
                            for order in detailed for record in order["records"]))
        first = detailed[0]["records"][0]
        self.assertEqual(first["target"], [3, 2])
        self.assertEqual(first["padded_target"], [3, 2, 0])
        self.assertEqual(first["next_path_word"], "NNNEENEE")
        formula = self.rebuilt["formula_replay_orders"]
        self.assertEqual((formula[0]["n"], formula[-1]["n"]), (21, 100))
        self.assertTrue(all(not row["inverse_paths_recomputed_in_this_order"] for row in formula))

    def test_10_deterministic_rebuild_and_missing_target_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "rebuilt.json"
            result = run_module("--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            self.assertEqual(adl.verify_witness(output)["all_geometry_targets_checked"], 4851)
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")):
            after = json.dumps(adl.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)

    def test_11_tamper_overwrite_optimization_and_independent_replay(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["all_geometry_targets_checked"] = 4852
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(adl.VerificationError):
                adl.verify_witness(bad)
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        optimized = run_module("--verify", str(WITNESS), optimized=True)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        result = subprocess.run([sys.executable, str(VERIFIER), "--witness", str(WITNESS),
                                 "--sha256", HASH], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["status"], "ok")
        self.assertEqual(output["sha256"], HASH)
        self.assertTrue(output["full_witness_reconstructed"])
        self.assertTrue(output["byte_identical"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertEqual(digest(WITNESS), HASH)

    def test_12_invalid_inputs_explicit_checks_and_no_assert(self) -> None:
        calls = (lambda: adl.validate_order(2), lambda: adl.padded_target(3, 2),
                 lambda: adl.vertical_partition(2, 3), lambda: adl.area_cells(2, 3),
                 lambda: adl.word_formula(4, 2), lambda: adl.closed_word(2, 3),
                 lambda: adl.conditional_layer(2), lambda: adl.conditional_exponent(2, 3),
                 lambda: adl.canonical_layers(2),
                 lambda: adl.alternative_layer(3, 3, "unknown"))
        for call in calls:
            with self.assertRaises(adl.VerificationError):
                call()
        for path in (ROOT / "src" / "typeb" / "rowmotion" / "area_four_diagonal_lift.py", VERIFIER):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)), path)
        source = (ROOT / "src" / "typeb" / "rowmotion" / "area_four_diagonal_lift.py").read_text(
            encoding="utf-8")
        self.assertNotIn("load_targets(", source)
        self.assertNotIn("polynomials.json", source)

    def test_13_documentation_registration_navigation_and_boundaries(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四对角提升强制性.md").read_text(encoding="utf-8")
        for phrase in ("引理122.1", "定理122.2", "定理122.3", "NNNEEN", "EE", "NE",
                       "I_{n,r}", "每层一个", "纵向稳定", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第116轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        self.assertIn("指标混淆", log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T139", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("116", (ROOT / relative).read_text(encoding="utf-8"), relative)
        summary = self.rebuilt["summary"]
        self.assertFalse(summary["actual_target_assignment_identified"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertEqual(digest(OLD111), OLD111_HASH)
        self.assertEqual(digest(OLD115), OLD115_HASH)


if __name__ == "__main__":
    unittest.main()
