#!/usr/bin/env python3
"""第156轮：循环面积、相位乘积分解、面积选相障碍与文献边界。"""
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
from collections import Counter
from fractions import Fraction
from pathlib import Path

from typeb.transport import astb_cyclic_area_phase_split as split

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "astb-cyclic-area-phase-split.json"
VERIFIER = ROOT / "测试" / "只读循环面积相位分解验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "astb_cyclic_area_phase_split.py"
HASH = "ebe1395a87a58b9f0dd994714695725f0b714d42a3c74a1ed1655e6886380b9f"
OLD_WITNESSES = {
    "见证/运输/astb-return-phase-area-polynomial.json":
        "b9e0122b9706b89154bdc0b1534c810a4d06ac6e82a7ef455b43c0e32e62f764",
    "见证/运输/astb-cyclic-return-skeleton.json":
        "b4042f02cdf86f1c1207af7b6905d1e48827da15a1ca3dc0ada19c78c5d6899f",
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


class Round156Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = split.build_analysis()
        spec = importlib.util.spec_from_file_location("round156_independent_replay", VERIFIER)
        if spec is None or spec.loader is None:
            raise RuntimeError("cannot locate the independent replay module")
        cls.replay = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = cls.replay
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 27584)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["section"]), (156, 162))
        self.assertEqual(meta["module"],
                         "src/typeb/transport/astb_cyclic_area_phase_split.py")
        self.assertEqual(meta["witness"], "见证/运输/astb-cyclic-area-phase-split.json")
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])
        self.assertIn("independent reproductions", meta["literature_status"])
        self.assertIn("arXiv:2509.14467", meta["literature_reference"])
        self.assertEqual(self.main["summary"], {
            "exhaustive_orders": 8,
            "balanced_words_checked": 17576,
            "dyck_words_checked": 2055,
            "marked_phase_terms_checked": 31042,
            "rotation_covariance_checks": 17576,
            "multi_cut_words": 8162,
            "formula_orders": 50,
            "joint_area_return_coefficients_checked": 272000,
            "cyclic_area_coefficients_checked": 20875,
            "main_band_positions_checked": 2548,
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)
        self.assertFalse((ROOT / ".astb-cyclic-area-phase-split.dev.json").exists())

    def test_02_intrinsic_area_and_every_legal_rotation(self) -> None:
        for n in range(1, 7):
            for word in split.balanced_words(n):
                heights = split.height_profile(word)
                intrinsic = split.cyclic_area(word)
                direct = sum(heights[i] for i, bit in enumerate(word)
                             if bit == "1") - n * min(heights)
                self.assertEqual(intrinsic, direct)
                self.assertEqual(intrinsic, self.replay.cyclic_area_independent(word))
                cuts = split.minimum_cut_positions(word)
                terms = split.return_phase_terms(word)
                self.assertEqual(tuple(cut for cut, _ in terms), cuts)
                for cut, area in terms:
                    dyck = split.rotate_right(word, -cut)
                    self.assertTrue(split.dyck_bits(dyck))
                    relative = sum(heights[i] - heights[cut]
                                   for i, bit in enumerate(word) if bit == "1")
                    self.assertEqual(area, intrinsic)
                    self.assertEqual(area, relative)
                    self.assertEqual(area, split.dyck_area(dyck))
                    self.assertEqual(area, split.dyck_area_from_one_positions(dyck))
                    self.assertEqual(split.return_count(dyck), len(cuts))
                self.assertEqual(split.cyclic_area(split.rotate_right(word)), intrinsic)
        example = self.main["examples"]["nontrivial_equal_area_example"]
        self.assertEqual(example["word"], "110010")
        self.assertEqual(example["minimum_cuts"], [0, 4])
        self.assertEqual(example["legal_dyck_rotations"], ["110010", "101100"])
        self.assertEqual(example["ordinary_areas"], [1, 1])
        self.assertEqual(example["return_counts"], [2, 2])

    def test_03_phase_splitting_rotation_law_and_area_pointing_obstruction(self) -> None:
        for n in range(1, 7):
            for word in split.balanced_words(n):
                cuts = split.minimum_cut_positions(word)
                terms = split.return_phase_terms(word)
                areas = [area for _, area in terms]
                pure = tuple((cut, 0) for cut in cuts)
                self.assertEqual(terms, tuple((cut, split.cyclic_area(word))
                                              for cut in cuts))
                minimizing = [cut for cut, area in terms if area == min(areas)]
                maximizing = [cut for cut, area in terms if area == max(areas)]
                self.assertEqual(tuple(minimizing), cuts)
                self.assertEqual(tuple(maximizing), cuts)
                rotated = split.rotate_right(word)
                shifted = tuple(sorted(((cut + 1) % (2 * n), area)
                                       for cut, area in terms))
                self.assertEqual(split.return_phase_terms(rotated), shifted)
                shifted_pure = tuple(sorted(((cut + 1) % (2 * n), 0)
                                            for cut, _ in pure))
                actual_pure = tuple((cut, 0) for cut, _ in
                                    split.return_phase_terms(rotated))
                self.assertEqual(actual_pure, shifted_pure)
        self.assertIn("P_w(x,q)=q^alpha_circ(w)*Pi_w(x)",
                      self.main["definitions"]["splitting"])

    def test_04_area_return_first_return_recurrence_and_direct_census(self) -> None:
        self.assertEqual(split.area_return_polynomials(0), ((1,),))
        for n in range(1, 9):
            degree = n * (n - 1) // 2
            direct = [[0] * (degree + 1) for _ in range(n + 1)]
            for dyck in split.dyck_words(n):
                direct[split.return_count(dyck)][split.dyck_area(dyck)] += 1
            rows = split.area_return_polynomials(n)
            self.assertEqual(len(rows), n + 1)
            for r in range(1, n + 1):
                expected = rows[r]
                self.assertEqual(tuple(direct[r][:len(expected)]), expected)
                self.assertFalse(any(direct[r][len(expected):]))
                fresh = [0] * (degree + 1)
                for k in range(1, n - r + 2):
                    product = split.polynomial_multiply(
                        split.area_q_catalan(k - 1),
                        split.area_return_polynomials(n - k)[r - 1])
                    for area, coefficient in enumerate(product):
                        fresh[area + k - 1] += coefficient
                self.assertEqual(split.polynomial_trim(fresh), expected)
            self.assertEqual(split.polynomial_sum(rows), split.area_q_catalan(n))
            histogram = Counter(split.dyck_area(dyck) for dyck in split.dyck_words(n))
            self.assertEqual(tuple(histogram[i] for i in range(degree + 1)),
                             split.area_q_catalan(n))

    def test_05_unmarked_cyclic_area_return_weighted_formula(self) -> None:
        for n in range(1, 9):
            degree = n * (n - 1) // 2
            histogram = Counter(split.cyclic_area(word)
                                for word in split.balanced_words(n))
            direct = tuple(histogram[i] for i in range(degree + 1))
            polynomial = split.cyclic_area_q_polynomial(n)
            self.assertEqual(direct, polynomial)
            weighted = [Fraction(0) for _ in range(degree + 1)]
            for dyck in split.dyck_words(n):
                weighted[split.dyck_area(dyck)] += Fraction(
                    2 * n, split.return_count(dyck))
            self.assertEqual(tuple(int(value) for value in weighted), polynomial)
            self.assertTrue(all(value.denominator == 1 for value in weighted))
            self.assertEqual(sum(polynomial), math.comb(2 * n, n))
            self.assertEqual((polynomial[0], polynomial[-1]), (2, 2 * n))
            self.assertEqual(polynomial, self.replay.cyclic_polynomial(n))
        certificate = self.main["formula_certificate"]
        self.assertEqual(certificate["orders_checked"], 50)
        self.assertEqual(certificate["joint_area_return_coefficients_checked"], 272000)
        self.assertEqual(certificate["cyclic_area_coefficients_checked"], 20875)
        for row in certificate["records"]:
            n = row["n"]
            self.assertEqual(row["degree"], n * (n - 1) // 2)
            self.assertEqual(row["coefficient_sum"], math.comb(2 * n, n))
            self.assertEqual(row["constant_coefficient"], 2)
            self.assertEqual(row["top_coefficient"], 2 * n)
            self.assertTrue(row["sum_over_returns_is_area_q_catalan"])
            self.assertTrue(row["coefficients_are_nonnegative_integers"])

    def test_06_extremal_classes_and_main_band_certificate(self) -> None:
        for n in range(1, 9):
            words = split.balanced_words(n)
            zero, maximum = split.expected_extremal_words(n)
            self.assertEqual({word for word in words if split.cyclic_area(word) == 0}, zero)
            self.assertEqual({word for word in words
                              if split.cyclic_area(word) == n * (n - 1) // 2}, maximum)
            self.assertEqual((len(zero), len(maximum)), (2, 2 * n))
        for n in range(2, 31):
            for r in range(2 * n):
                word = split.rotate_right("0" * n + "1" * n, r)
                cut = (n + r) % (2 * n)
                area = n * (n - 1) // 2
                self.assertEqual(split.minimum_cut_positions(word), (cut,))
                self.assertEqual(split.return_phase_terms(word), ((cut, area),))
        band = self.main["main_band_certificate"]
        self.assertEqual(band["orders_checked"], 49)
        self.assertEqual(band["positions_checked"], 2548)
        self.assertEqual(band["formula"],
                         "P_(z_r)=q^(binom(n,2))*x^(n+r mod 2n)")

    def test_07_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.serialized(self.independent), WITNESS.read_bytes())
        self.assertEqual(self.replay.serialized(self.main),
                         self.replay.serialized(self.independent))
        self.assertNotIn("typeb", self.replay.__dict__)
        boundary = self.main["evidence_boundary"]
        self.assertIn("All legal cycle-lemma rotations have the same ordinary Dyck area.",
                      boundary["arbitrary_order_proved"])
        self.assertIn("Area-minimizing and area-maximizing legal cut sets both equal C(w).",
                      boundary["arbitrary_order_proved"])
        self.assertTrue(any("orders one through eight" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("order fifty" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("No natural integer scalarization" in text
                            for text in boundary["not_claimed"]))
        self.assertTrue(any("not claimed as a new external theorem" in text
                            for text in boundary["not_claimed"]))
        self.assertFalse(boundary["original_problem_solved"])

    def test_08_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(HASH, result.stdout)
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
            with self.assertRaises(split.VerificationError):
                split.verify_witness(bad)

    def test_09_project_verify_optimized_refusal_invalid_inputs_and_no_overwrite(self) -> None:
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
        for function, argument in ((split.rotate_right, ""),
                                   (split.minimum_cut_positions, "1111"),
                                   (split.return_phase_terms, "1111"),
                                   (split.cyclic_area, "1111"),
                                   (split.dyck_area, "0101")):
            with self.assertRaises(split.VerificationError):
                function(argument)
        with self.assertRaises(split.VerificationError):
            split.area_return_polynomials(-1)
        with self.assertRaises(split.VerificationError):
            split.cyclic_area_q_polynomial(0)
        with self.assertRaises(split.VerificationError):
            split.write_new({}, WITNESS)
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "new.json"
            split.write_new({"integer": 1}, target)
            original = target.read_bytes()
            with self.assertRaises(split.VerificationError):
                split.write_new({"integer": 2}, target)
            self.assertEqual(target.read_bytes(), original)
        self.assertEqual(digest(WITNESS), HASH)

    def test_10_ast_no_solver_target_isolation_and_json_integer_discipline(self) -> None:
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

    def test_11_theorem_log_literature_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "循环面积相位分解.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第156轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定义162.1", "定理162.1", "引理162.1", "定理162.2",
                       "定理162.3", "定理162.4", "引理162.2", "定理162.5",
                       "162.6 实现", "面积选相不能产生典范指向", "不宣称外部首创", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "候选选择与撤回", "novelty 降级",
                       "面积最小切点", "不开始第157轮", HASH):
            self.assertIn(phrase, log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T205", "id: T206", HASH,
                       "arXiv:2509.14467"):
            self.assertIn(phrase, registry)
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 162 | [循环面积相位分解]", theorem_index)
        self.assertIn("第156轮已经完成面积选相关口",
                      (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        literature = (ROOT / "文档" / "文献.md").read_text(encoding="utf-8")
        self.assertIn("arXiv:2509.14467", literature)
        self.assertIn("只登记为独立复现的文献输入", literature)
        self.assertIn("第156轮聚焦验收记录",
                      (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读循环面积相位分解验证.py", test_readme)
        self.assertIn("test_第156轮.py", test_readme)

    def test_12_quick_entry_counts_registry_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读循环面积相位分解验证.py")', quick)
        self.assertIn('run("src/typeb/transport/astb_cyclic_area_phase_split.py", "--verify")', quick)
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 229)
        self.assertEqual(registry["witness_hash_records_checked"], 223)
        self.assertEqual(registry["through_round"], 160)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(WITNESS.stat().st_size, 27584)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)


if __name__ == "__main__":
    unittest.main()
