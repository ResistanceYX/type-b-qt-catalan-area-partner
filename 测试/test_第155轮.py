#!/usr/bin/env python3
"""第155轮：面积分级返回相位多项式、旋转协变、聚合分解与证据边界。"""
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
from pathlib import Path

from typeb.transport import astb_return_phase_area_polynomial as phase

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "astb-return-phase-area-polynomial.json"
VERIFIER = ROOT / "测试" / "只读面积分级返回相位多项式验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "astb_return_phase_area_polynomial.py"
HASH = "b9e0122b9706b89154bdc0b1534c810a4d06ac6e82a7ef455b43c0e32e62f764"
OLD_WITNESSES = {
    "见证/运输/astb-cyclic-return-skeleton.json":
        "b4042f02cdf86f1c1207af7b6905d1e48827da15a1ca3dc0ada19c78c5d6899f",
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


class Round155Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = phase.build_analysis()
        spec = importlib.util.spec_from_file_location("round155_independent_replay", VERIFIER)
        if spec is None or spec.loader is None:
            raise RuntimeError("cannot locate the independent replay module")
        cls.replay = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = cls.replay
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 48617)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["date"]), (155, "2026-12-05"))
        self.assertEqual(meta["witness_kind"], "astb-return-phase-area-polynomial-round155-v1")
        self.assertTrue(meta["existing_astb_rotation_coordinate_used_as_input"])
        self.assertTrue(meta["ordinary_area_q_catalan_is_classical_input"])
        self.assertFalse(meta["new_astb_bijection_claimed"])
        self.assertTrue(meta["new_global_path_sensitive_structure_constructed"])
        self.assertFalse(meta["construction_reads_target_coefficients"])
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["saved_target_compared"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["local_layer_model_used"])
        self.assertFalse(meta["new_area_partner_constructed"])
        self.assertFalse(meta["return_phase_polynomial_is_complete_coordinate"])
        self.assertFalse(meta["single_root_evaluation_recovers_phase"])
        self.assertFalse(meta["original_problem_solved"])
        self.assertEqual(self.main["summary"], {
            "exhaustive_orders": 8,
            "balanced_words_checked": 17576,
            "dyck_words_checked": 2055,
            "marked_phase_area_terms": 31042,
            "rotation_covariance_checks": 17576,
            "phase_forgetting_invariance_checks": 17576,
            "dyck_area_crosschecks": 33097,
            "formula_orders": 50,
            "main_band_orders": 49,
            "main_band_positions_checked": 2548,
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)

    def test_02_two_area_formulas_and_exhaustive_census(self) -> None:
        for n in range(1, 6):
            for dyck in phase.dyck_words(n):
                self.assertTrue(phase.dyck_bits(dyck))
                area = phase.dyck_area(dyck)
                self.assertEqual(area, phase.dyck_area_from_one_positions(dyck))
                self.assertGreaterEqual(area, 0)
                self.assertLessEqual(area, n * (n - 1) // 2)
            self.assertEqual(phase.dyck_area("1" * n + "0" * n), n * (n - 1) // 2)
            self.assertEqual(phase.dyck_area("10" * n), 0)
        rows = self.main["exhaustive_orders"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 9)))
        self.assertEqual([row["balanced_words_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924, 3432, 12870])
        self.assertEqual([row["dyck_words_checked"] for row in rows],
                         [1, 2, 5, 14, 42, 132, 429, 1430])
        for row in rows:
            n = row["order"]
            self.assertEqual(row["marked_phase_area_terms"],
                             2 * n * math.comb(2 * n, n) // (n + 1))
            self.assertEqual(row["rotation_covariance_checks"], math.comb(2 * n, n))
            self.assertEqual(row["phase_forgetting_invariance_checks"], math.comb(2 * n, n))
            self.assertEqual(row["dyck_area_crosschecks"],
                             row["marked_phase_area_terms"] + row["dyck_words_checked"])
            self.assertTrue(row["q_catalan_matches_direct_enumeration"])
            self.assertTrue(row["aggregate_factorization_verified"])

    def test_03_first_return_recurrence_and_direct_q_catalan(self) -> None:
        self.assertEqual(phase.area_q_catalan(0), (1,))
        for n in range(1, 9):
            histogram = Counter(phase.dyck_area(dyck) for dyck in phase.dyck_words(n))
            direct = tuple(histogram[degree]
                           for degree in range(n * (n - 1) // 2 + 1))
            polynomial = phase.area_q_catalan(n)
            self.assertEqual(direct, polynomial)
            fresh = [0] * len(polynomial)
            for k in range(1, n + 1):
                product = phase.polynomial_multiply(phase.area_q_catalan(k - 1),
                                                    phase.area_q_catalan(n - k))
                for degree, coefficient in enumerate(product):
                    fresh[degree + k - 1] += coefficient
            self.assertEqual(tuple(fresh), polynomial)
        formula = self.main["formula_certificate"]
        self.assertEqual(formula["orders_checked"], 50)
        self.assertEqual(formula["formula_range"], [1, 50])
        for row in formula["rows"]:
            n = row["order"]
            self.assertEqual(row["degree"], n * (n - 1) // 2)
            self.assertEqual(row["coefficient_sum"], math.comb(2 * n, n) // (n + 1))
            self.assertTrue(row["first_return_recurrence_verified"])

    def test_04_rotation_covariance_and_phase_forgetting_invariance(self) -> None:
        for n in range(1, 6):
            size = 2 * n
            for word in phase.balanced_words(n):
                terms = phase.return_phase_terms(word)
                shifted = phase.return_phase_terms(phase.rotate_right(word))
                self.assertEqual(shifted, phase.shift_terms(terms, 1, size))
                self.assertEqual(Counter(area for _, area in shifted),
                                 Counter(area for _, area in terms))
                restored = phase.shift_terms(shifted, -1, size)
                self.assertEqual(restored, terms)
        theorems = self.main["arbitrary_order_theorems"]
        self.assertTrue(theorems["return_phase_rotation_covariance"])
        self.assertTrue(theorems["root_of_unity_covariance_follows_exactly"])
        self.assertTrue(theorems["phase_forgetting_specialization_is_rowmotion_invariant"])

    def test_05_marked_bijection_and_aggregate_factorization(self) -> None:
        for n in range(1, 5):
            size = 2 * n
            aggregate = Counter()
            marked = set()
            images = set()
            for word in phase.balanced_words(n):
                for cut, area in phase.return_phase_terms(word):
                    dyck = phase.rotate_right(word, -cut)
                    self.assertTrue(phase.dyck_bits(dyck))
                    self.assertEqual(phase.dyck_area(dyck), area)
                    self.assertEqual(phase.rotate_right(dyck, cut), word)
                    marked.add((word, cut))
                    images.add((dyck, cut))
                    aggregate[cut, area] += 1
            expected = Counter()
            for dyck in phase.dyck_words(n):
                area = phase.dyck_area(dyck)
                for cut in range(size):
                    expected[cut, area] += 1
                    word = phase.rotate_right(dyck, cut)
                    self.assertIn((word, cut), marked)
                    self.assertEqual(phase.rotate_right(word, -cut), dyck)
            self.assertEqual(aggregate, expected)
            self.assertEqual(marked, {(phase.rotate_right(dyck, cut), cut)
                                      for dyck, cut in images})
            self.assertEqual(len(marked), len(images))
            self.assertEqual(len(marked), size * len(phase.dyck_words(n)))
            self.assertEqual(sum(aggregate.values()), len(marked))

    def test_06_principal_band_monomials_and_three_required_values(self) -> None:
        band = self.main["main_band_certificate"]
        self.assertEqual(band["orders_checked"], 49)
        self.assertEqual(band["positions_checked"], 2548)
        self.assertEqual(band["formula_range"], [2, 50])
        for n in range(2, 31):
            size = 2 * n
            area = n * (n - 1) // 2
            seen = set()
            for r in range(size):
                word = phase.rotate_right("0" * n + "1" * n, r)
                terms = phase.return_phase_terms(word)
                self.assertEqual(terms, (((n + r) % size, area),))
                seen.add(terms)
            self.assertEqual(len(seen), size)
            row = band["rows"][n - 2]
            self.assertEqual(row["zero"],
                             {"r": 0, "term": [n, area], "required_partner_value": n * n})
            self.assertEqual(row["full"],
                             {"r": size - 1, "term": [n - 1, area],
                              "required_partner_value": 0})
            self.assertEqual(row["high_depth_one"],
                             {"r": size - 2, "term": [n - 2, area],
                              "required_partner_value": 1})
            self.assertEqual(len({n * n, 0, 1}), 3)
            self.assertTrue(row["three_terms_pairwise_distinct"])
            self.assertFalse(row["x_equals_one_specialization_distinguishes_endpoints"])
            self.assertFalse(row["phase_forgetting_scalarization_can_be_area_partner"])
            self.assertFalse(row["general_polynomial_is_rowmotion_invariant"])

    def test_07_second_order_records_and_two_exact_counterexamples(self) -> None:
        records = self.main["second_order_complete_records"]
        self.assertEqual(len(records), 6)
        self.assertEqual(records, phase.second_order_records())
        self.assertEqual([row["word"] for row in records], phase.balanced_words(2))
        for row in records:
            terms = phase.return_phase_terms(row["word"])
            self.assertEqual(row["terms"], [list(term) for term in terms])
            self.assertEqual(row["polynomial"], phase.polynomial_text(terms))
        collision = self.main["fourth_order_collision_example"]
        self.assertEqual(collision, phase.fourth_order_collision_example())
        first, second = collision["words"]
        self.assertEqual((first, second), ("11100100", "11011000"))
        self.assertEqual(phase.return_phase_terms(first), ((0, 4),))
        self.assertEqual(phase.return_phase_terms(second), ((0, 4),))
        self.assertTrue(all(phase.rotate_right(first, amount) != second
                            for amount in range(8)))
        self.assertFalse(collision["return_phase_polynomial_is_complete_coordinate"])
        periodic = self.main["periodic_root_vanishing_example"]
        self.assertEqual(periodic, phase.periodic_root_vanishing_example())
        self.assertEqual(periodic["word"], "101010")
        self.assertEqual(periodic["terms"], [[0, 0], [2, 0], [4, 0]])
        self.assertEqual(periodic["primitive_sixth_root_evaluation"], 0)
        self.assertFalse(periodic["floating_point_used"])
        self.assertFalse(periodic["single_root_evaluation_recovers_phase"])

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
        self.assertTrue(boundary["no_scalar_return_phase_statistic_is_endorsed_as_partner"])
        self.assertTrue(boundary["general_polynomial_noninvariance_does_not_imply_partner_existence"])
        self.assertTrue(boundary["phase_forgetting_specialization_remains_obstructed"])
        self.assertTrue(boundary["return_phase_polynomial_is_a_compression_not_a_complete_coordinate"])
        self.assertTrue(boundary["single_root_evaluation_can_vanish_on_periodic_words"])
        self.assertTrue(boundary["root_of_unity_covariance_does_not_guarantee_nonzero_evaluation"])
        self.assertFalse(boundary["original_problem_solved"])

    def test_09_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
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
            with self.assertRaises(phase.VerificationError):
                phase.verify_witness(bad)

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
        with self.assertRaises(phase.VerificationError):
            phase.rotate_right("")
        with self.assertRaises(phase.VerificationError):
            phase.minimum_cut_positions("1111")
        with self.assertRaises(phase.VerificationError):
            phase.return_phase_terms("1111")
        with self.assertRaises(phase.VerificationError):
            phase.dyck_area("0101")
        with self.assertRaises(phase.VerificationError):
            phase.area_q_catalan(-1)
        with self.assertRaises(phase.VerificationError):
            phase.write_new({}, WITNESS)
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
                   "面积分级返回相位多项式.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第155轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("引理161.1", "定义161.1", "定理161.1", "定理161.2",
                       "定理161.3", "定理161.4", "不是完整可逆坐标",
                       "不自行开始第156轮", HASH):
            self.assertIn(phrase, theorem)
        self.assertNotIn("旋轉", theorem)
        for phrase in ("问题产生的本质", "开发纠错", "一般多项式非不变不等于任何标量化自然或成功",
                       "四阶", "三阶", "不开始第156轮", HASH):
            self.assertIn(phrase, log)
        self.assertFalse(self.main["metadata"]["original_problem_solved"])
        self.assertFalse(self.main["summary"]["natural_area_partner_constructed"])
        self.assertFalse(self.main["evidence_boundary"]["original_problem_solved"])
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T203", "id: T204", HASH):
            self.assertIn(phrase, registry)
        self.assertIn("第155轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 161 | [面积分级返回相位多项式]", theorem_index)
        self.assertIn("第155轮已完成上述具体构造关口",
                      (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积分级返回相位多项式验证.py", test_readme)
        self.assertIn("test_第155轮.py", test_readme)

    def test_13_quick_entry_counts_registry_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读面积分级返回相位多项式验证.py")', quick)
        self.assertIn('run("src/typeb/transport/astb_return_phase_area_polynomial.py", "--verify")', quick)
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 229)
        self.assertEqual(registry["witness_hash_records_checked"], 223)
        self.assertEqual(registry["through_round"], 160)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(WITNESS.stat().st_size, 48617)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)


if __name__ == "__main__":
    unittest.main()
