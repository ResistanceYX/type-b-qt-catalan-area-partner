#!/usr/bin/env python3
"""第154轮：合法相位、循环返回骨架、精确计数与主带相位障碍。"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import math
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.transport import astb_cyclic_return_skeleton as crs

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "astb-cyclic-return-skeleton.json"
VERIFIER = ROOT / "测试" / "只读循环返回骨架相位障碍验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "astb_cyclic_return_skeleton.py"
HASH = "b4042f02cdf86f1c1207af7b6905d1e48827da15a1ca3dc0ada19c78c5d6899f"
OLD_WITNESSES = {
    "见证/行运动/面积四前提撤回双规范审计.json":
        "6aab9f623ddfedc23cfa3997c1251716dd58346c4fa985cb0f03cf150bab4bd5",
    "见证/运输/astb-balanced-area.json":
        "a5c1b531066a5415e76a730bd6a3f057f88e91b0c9de34fa33a0b19167ab4491",
    "见证/运输/rowvacuation-dihedral-obstruction.json":
        "847537412fca2294ccc073fc9038b9cf6fab59fa5320f7924627605b7a524b9a",
    "见证/行运动/boundary-correction-obstruction.json":
        "b1439c4b6a41cf935ef6289dc93e96845d0c41d96f06e6a646a149f788f533c1",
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


class Round154Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = crs.build_analysis()
        spec = importlib.util.spec_from_file_location("round154_independent_replay", VERIFIER)
        if spec is None or spec.loader is None:
            raise RuntimeError("cannot locate the independent replay module")
        cls.replay = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = cls.replay
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 101239)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["date"]), (154, "2026-12-05"))
        self.assertEqual(meta["witness_kind"], "astb-cyclic-return-skeleton-round154-v1")
        self.assertTrue(meta["existing_astb_rotation_coordinate_used_as_input"])
        self.assertFalse(meta["new_astb_bijection_claimed"])
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["saved_target_compared"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["local_layer_model_used"])
        self.assertTrue(meta["new_global_path_sensitive_structure_constructed"])
        self.assertIn("not a complete reversible coordinate", meta["new_structure"])
        self.assertFalse(meta["new_area_partner_constructed"])
        self.assertFalse(meta["phase_sensitive_partner_proved_impossible"])
        self.assertFalse(meta["original_problem_solved"])
        self.assertEqual(self.main["summary"], {
            "exhaustive_orders": 8,
            "balanced_words_checked": 17576,
            "dyck_words_checked": 2055,
            "legal_rotation_trials": 268284,
            "marked_legal_pairs": 31042,
            "rotation_skeleton_invariance_checks": 17576,
            "rotation_phase_shift_checks": 17576,
            "formula_orders": 100,
            "main_band_orders": 99,
            "main_band_positions_checked": 10098,
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)

    def test_02_minimum_cuts_legal_phases_returns_and_exhaustive_census(self) -> None:
        for n in range(1, 5):
            for word in crs.balanced_words(n):
                record = crs.word_record(word)
                legal = tuple(record["legal_amounts"])
                cuts = tuple(record["minimum_cut_positions"])
                self.assertTrue(legal)
                self.assertEqual(legal, tuple(sorted((-c) % (2 * n) for c in cuts)))
                self.assertEqual(len(record["skeleton_multiset"]), len(legal))
                for rotation in record["legal_rotations"]:
                    dyck = rotation["dyck_word"]
                    self.assertTrue(crs.dyck_bits(dyck))
                    composition = tuple(rotation["return_composition"])
                    self.assertEqual(composition, crs.return_composition(dyck))
                    self.assertEqual(len(composition), len(legal))
                    self.assertEqual(sum(composition), n)
        rows = self.main["exhaustive_orders"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 9)))
        self.assertEqual([row["balanced_words_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924, 3432, 12870])
        self.assertEqual([row["dyck_words_checked"] for row in rows],
                         [1, 2, 5, 14, 42, 132, 429, 1430])
        for row in rows:
            n = row["order"]
            self.assertEqual(row["legal_rotation_trials"], 2 * n * math.comb(2 * n, n))
            self.assertEqual(row["marked_legal_pairs"],
                             2 * n * math.comb(2 * n, n) // (n + 1))
            self.assertEqual(dict(row["balanced_legal_count_histogram"]),
                             {m: crs.expected_balanced_legal_count(n, m)
                              for m in range(1, n + 1)})
            self.assertEqual(dict(row["dyck_return_count_histogram"]),
                             {m: crs.expected_dyck_return_count(n, m)
                              for m in range(1, n + 1)})
            self.assertTrue(row["all_histogram_entries_match_closed_formulas"])

    def test_03_marked_bijection_lagrange_formulas_totals_and_mean(self) -> None:
        for n in range(1, 5):
            size = 2 * n
            marked = set()
            images = set()
            for word in crs.balanced_words(n):
                for amount in crs.legal_rotation_amounts(word):
                    dyck = crs.rotate_right(word, amount)
                    cut = (-amount) % size
                    marked.add((word, amount))
                    images.add((dyck, cut))
                    self.assertEqual(crs.rotate_right(dyck, cut), word)
                    self.assertEqual(len(crs.return_composition(dyck)),
                                     len(crs.legal_rotation_amounts(word)))
            self.assertEqual(len(marked), len(images))
            self.assertEqual(len(marked), size * len(crs.dyck_words(n)))
            for dyck in crs.dyck_words(n):
                for cut in range(size):
                    word = crs.rotate_right(dyck, cut)
                    amount = (-cut) % size
                    self.assertIn(amount, crs.legal_rotation_amounts(word))
                    self.assertEqual(crs.rotate_right(word, amount), dyck)
                    self.assertIn((word, amount), marked)
        formula = self.main["formula_certificate"]
        self.assertEqual(formula["orders_checked"], 100)
        self.assertEqual(formula["formula_range"], [1, 100])
        self.assertEqual(formula["marked_pair_identity"], "m*A(n,m)=2*n*D(n,m)")
        for row in formula["rows"]:
            n = row["order"]
            central = math.comb(2 * n, n)
            catalan = central // (n + 1)
            total_a = sum(crs.expected_balanced_legal_count(n, m)
                          for m in range(1, n + 1))
            total_d = sum(crs.expected_dyck_return_count(n, m)
                          for m in range(1, n + 1))
            self.assertEqual((row["balanced_words"], row["dyck_words"]), (central, catalan))
            self.assertEqual((total_a, total_d), (central, catalan))
            self.assertEqual(row["marked_legal_pairs"], 2 * n * catalan)
            self.assertEqual(row["marked_legal_pairs"] * (n + 1), 2 * n * central)
            for m in range(1, n + 1):
                a = crs.expected_balanced_legal_count(n, m)
                d = crs.expected_dyck_return_count(n, m)
                self.assertEqual(m * a, 2 * n * d)
                self.assertEqual(d * n, m * math.comb(2 * n - m - 1, n - m))

    def test_04_rotation_skeleton_invariance_phase_shift_and_marked_assignment(self) -> None:
        for n in range(1, 6):
            size = 2 * n
            for word in crs.balanced_words(n):
                record = crs.word_record(word)
                shifted = crs.word_record(crs.rotate_right(word))
                self.assertEqual(shifted["skeleton_multiset"], record["skeleton_multiset"])
                expected_amounts = sorted((a - 1) % size for a in record["legal_amounts"])
                self.assertEqual(shifted["legal_amounts"], expected_amounts)
                expected_assignment = {
                    ((row["amount"] - 1) % size, row["dyck_word"])
                    for row in record["legal_rotations"]
                }
                actual_assignment = {
                    (row["amount"], row["dyck_word"]) for row in shifted["legal_rotations"]
                }
                self.assertEqual(actual_assignment, expected_assignment)
        self.assertTrue(self.main["arbitrary_order_theorems"]
                        ["skeleton_rotation_invariance_and_phase_shift"])

    def test_05_principal_band_common_skeleton_and_three_required_values(self) -> None:
        band = self.main["main_band_certificate"]
        self.assertEqual(band["orders_checked"], 99)
        self.assertEqual(band["positions_checked"], 10098)
        self.assertEqual(band["formula_range"], [2, 100])
        self.assertEqual(band["unique_legal_amount"], "a=n-r (mod 2n)")
        self.assertEqual(band["unique_minimum_cut"], "c=n+r (mod 2n)")
        for n in range(2, 31):
            size = 2 * n
            principal = "1" * n + "0" * n
            for r in range(size):
                word = crs.rotate_right("0" * n + "1" * n, r)
                record = crs.word_record(word)
                self.assertEqual(record["legal_amounts"], [(n - r) % size])
                self.assertEqual(record["minimum_cut_positions"], [(n + r) % size])
                self.assertEqual(record["skeleton_multiset"], [principal])
            row = band["rows"][n - 2]
            self.assertEqual(row["zero"],
                             {"r": 0, "area": 0, "legal_amount": n,
                              "cut_position": n, "required_partner_value": n * n})
            self.assertEqual(row["full"]["required_partner_value"], 0)
            self.assertEqual(row["full"]["area"], n * n)
            self.assertEqual(row["high_depth_one"]["required_partner_value"], 1)
            self.assertEqual(row["high_depth_one"]["area"], n * n - 1)
            self.assertEqual(len({n * n, 0, 1}), 3)
            self.assertFalse(row["skeleton_only_or_rowmotion_invariant_partner_possible"])
            self.assertFalse(row["phase_sensitive_partner_excluded_by_this_certificate"])

    def test_06_periodic_multiplicity_and_second_order_complete_records(self) -> None:
        example = self.main["phase_loss_example"]
        self.assertEqual(example, crs.phase_loss_example())
        self.assertEqual(example["word"], "101010")
        self.assertEqual(example["legal_amounts"], [0, 2, 4])
        self.assertEqual(example["minimum_cut_positions"], [0, 2, 4])
        self.assertEqual(example["skeleton_multiset"], ["101010"] * 3)
        self.assertEqual(example["distinct_skeleton_words"], 1)
        self.assertEqual(example["legal_phase_count"], 3)
        self.assertEqual(crs.return_composition("101010"), (1, 1, 1))
        self.assertTrue(example["skeleton_retains_return_multiplicity_but_not_original_phase"])
        records = self.main["second_order_complete_records"]
        self.assertEqual(len(records), 6)
        self.assertEqual([row["word"] for row in records], crs.balanced_words(2))
        self.assertEqual(records, crs.second_order_records())

    def test_07_order6_unpaired_collision_but_marked_assignments_differ(self) -> None:
        example = self.main["phase_skeleton_noninjectivity_example"]
        self.assertEqual(example, crs.phase_skeleton_noninjectivity_example())
        word, other = example["words"]
        self.assertEqual((word, other), ("111000110100", "110100111000"))
        self.assertEqual(crs.rotate_right(word, 6), other)
        first, second = crs.word_record(word), crs.word_record(other)
        first_key = (first["legal_amounts"], first["skeleton_multiset"])
        second_key = (second["legal_amounts"], second["skeleton_multiset"])
        self.assertEqual(first_key, second_key)
        self.assertEqual(example["shared_legal_amounts"], [0, 6])
        self.assertEqual(example["shared_skeleton_multiset"],
                         ["110100111000", "111000110100"])
        first_assignment = {row["amount"]: row["dyck_word"] for row in first["legal_rotations"]}
        second_assignment = {row["amount"]: row["dyck_word"] for row in second["legal_rotations"]}
        self.assertEqual(first_assignment, {0: word, 6: other})
        self.assertEqual(second_assignment, {0: other, 6: word})
        self.assertNotEqual(first_assignment, second_assignment)
        self.assertTrue(example["marked_rotation_assignments_differ"])
        self.assertFalse(example["unpaired_phase_skeleton_is_complete_coordinate"])
        self.assertIn("one explicit finite counterexample", example["scope"])

    def test_08_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.serialized(self.independent), WITNESS.read_bytes())
        self.assertEqual(self.replay.serialized(self.main),
                         self.replay.serialized(self.independent))
        self.assertNotIn("typeb", self.replay.__dict__)
        boundary = self.main["evidence_boundary"]
        self.assertTrue(boundary["arbitrary_order_formulas_are_proved_not_extrapolated"])
        self.assertTrue(boundary["finite_exhaustion_is_regression_only"])
        self.assertTrue(boundary["no_saved_target_or_residual_was_read"])
        self.assertTrue(boundary["no_skeleton_statistic_is_endorsed_as_a_candidate"])
        self.assertTrue(boundary["rowmotion_invariant_obstruction_does_not_exclude_area_plus_phase_statistics"])
        self.assertTrue(boundary["unpaired_phase_skeleton_is_not_a_complete_reversible_coordinate"])
        self.assertTrue(boundary["noninjectivity_certificate_is_one_finite_counterexample_not_a_new_arbitrary_order_theorem"])
        self.assertFalse(boundary["original_problem_solved"])

    def test_09_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"balanced_words_checked": 17576', result.stdout)
            self.assertIn('"target_file_read": false', result.stdout)
        wrong_hash = run_replay(expected_hash="0" * 64)
        self.assertNotEqual(wrong_hash.returncode, 0)
        self.assertIn("sha256 mismatch", wrong_hash.stderr)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["balanced_words_checked"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n", encoding="utf-8")
            result = run_replay(witness=bad, expected_hash=None)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("mismatch", result.stderr)
            with self.assertRaises(crs.VerificationError):
                crs.verify_witness(bad)

    def test_10_project_verify_optimized_refusal_invalid_inputs_and_no_overwrite(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"balanced_words_checked": 17576', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with self.assertRaises(crs.VerificationError):
            crs.rotate_right("")
        with self.assertRaises(crs.VerificationError):
            crs.legal_rotation_amounts("1111")
        with self.assertRaises(crs.VerificationError):
            crs.return_positions("0101")
        with self.assertRaises(crs.VerificationError):
            crs.expected_dyck_return_count(2, 0)
        with self.assertRaises(crs.VerificationError):
            crs.write_new({}, WITNESS)
        self.assertEqual(digest(WITNESS), HASH)

    def test_11_ast_no_solver_target_isolation_and_json_integer_discipline(self) -> None:
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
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
                   "循环返回骨架与主带相位障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第154轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理160.1", "定理160.2", "定理160.3", "定理160.4", "定理160.5",
                       "不是完整可逆坐标", "不是说“所有全局统计量均失败”",
                       "不自行开始第155轮", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "六阶", "结构、坐标和双射不是同义词",
                       "不开始第155轮", HASH):
            self.assertIn(phrase, log)
        self.assertFalse(self.main["metadata"]["original_problem_solved"])
        self.assertFalse(self.main["summary"]["natural_area_partner_constructed"])
        self.assertFalse(self.main["evidence_boundary"]["original_problem_solved"])
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T201", "id: T202", HASH):
            self.assertIn(phrase, registry)
        self.assertIn("第154轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 160 | [循环返回骨架与主带相位障碍]", theorem_index)
        self.assertIn("第154轮已经按该裁决", (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读循环返回骨架相位障碍验证.py", test_readme)
        self.assertIn("test_第154轮.py", test_readme)

    def test_13_quick_entry_counts_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读循环返回骨架相位障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/astb_cyclic_return_skeleton.py", "--verify")', quick)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(WITNESS.stat().st_size, 101239)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)


if __name__ == "__main__":
    unittest.main()
