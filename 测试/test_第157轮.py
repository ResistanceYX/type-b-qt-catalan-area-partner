#!/usr/bin/env python3
"""第157轮：原点高度面积、主带闭式、周期稳定子与几何相位因子。"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.transport import astb_origin_height_stabilizer as origin

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "astb-origin-height-stabilizer.json"
VERIFIER = ROOT / "测试" / "只读原点高度稳定子验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "astb_origin_height_stabilizer.py"
HASH = "af48b9630af9a167a17d36c6db4241767bbb8ac0f89c2a6c1dd148b0ccd0e139"
OLD_WITNESSES = {
    "见证/运输/astb-cyclic-area-phase-split.json":
        "ebe1395a87a58b9f0dd994714695725f0b714d42a3c74a1ed1655e6886380b9f",
    "见证/运输/astb-return-phase-area-polynomial.json":
        "b9e0122b9706b89154bdc0b1534c810a4d06ac6e82a7ef455b43c0e32e62f764",
    "见证/运输/astb-cyclic-return-skeleton.json":
        "b4042f02cdf86f1c1207af7b6905d1e48827da15a1ca3dc0ada19c78c5d6899f",
    "见证/运输/astb-balanced-area.json":
        "a5c1b531066a5415e76a730bd6a3f057f88e91b0c9de34fa33a0b19167ab4491",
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


class Round157Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = origin.build_analysis()
        spec = importlib.util.spec_from_file_location("round157_independent_replay", VERIFIER)
        if spec is None or spec.loader is None:
            raise RuntimeError("cannot locate the independent replay module")
        cls.replay = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = cls.replay
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 16790)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["section"]), (157, 163))
        self.assertEqual(meta["module"],
                         "src/typeb/transport/astb_origin_height_stabilizer.py")
        self.assertEqual(meta["witness"], "见证/运输/astb-origin-height-stabilizer.json")
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])
        self.assertIn("no external first-discovery claim", meta["literature_status"])
        self.assertIn("Banderier", meta["literature_reference"])
        self.assertEqual(self.main["summary"], {
            "exhaustive_orders": 8,
            "balanced_words_checked": 17576,
            "height_orbit_terms_checked": 268284,
            "rotation_law_checks": 17576,
            "rotation_covariance_checks": 17576,
            "complement_covariance_checks": 17576,
            "nonprimitive_words": 108,
            "geometric_factorizations_checked": 35152,
            "nontrivial_geometric_factorizations": 216,
            "formula_orders": 50,
            "main_band_positions_checked": 2548,
            "alternating_period_orders_checked": 49,
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)

    def test_02_height_areas_exact_rotation_law_and_complement(self) -> None:
        for n in range(1, 7):
            for word in origin.balanced_words(n):
                areas = origin.height_areas(word)
                neg, pos, signed, absolute, _, _ = areas
                self.assertEqual(signed, pos - neg)
                self.assertEqual(absolute, pos + neg)
                self.assertEqual(areas, self.replay.areas(word))
                rotated = origin.rotate_right(word)
                following = origin.height_areas(rotated)
                self.assertEqual(following[:3], origin.rotation_law_rhs(word))
                delta = 2 * n if word[-1] == "1" else -2 * n
                self.assertEqual(following[2], signed + delta)
                self.assertEqual(following[2] % (2 * n), signed % (2 * n))
                complemented = origin.height_areas(origin.complement(word))
                self.assertEqual(complemented[:4], (pos, neg, -signed, absolute))
        example = self.main["examples"]["rotation_noninvariance"]
        self.assertEqual(example["word"], "0011")
        self.assertEqual(example["right_rotation"], "1001")
        self.assertEqual(example["areas_Aminus_Aplus_signed_absolute_min_max"],
                         [4, 0, -4, 4, -2, 0])
        self.assertEqual(example["rotated_areas"], [1, 1, 0, 2, -1, 1])
        self.assertEqual(example["signed_change"], 4)

    def test_03_stabilizer_pointing_obstruction_and_geometric_factors(self) -> None:
        for n in range(1, 7):
            for word in origin.balanced_words(n):
                period = origin.minimal_rotation_period(word)
                self.assertEqual(period, self.replay.period(word))
                self.assertEqual(origin.rotate_right(word, period), word)
                self.assertTrue(all(origin.rotate_right(word, p) != word
                                    for p in range(1, period)))
                cuts = origin.minimum_cut_positions(word)
                factor = origin.geometric_factor(cuts, period, 2 * n)
                base = factor["base_phases"]
                expected = sorted(b + j * period for b in base
                                  for j in range(2 * n // period))
                self.assertEqual(expected, list(cuts))
                self.assertEqual(factor["lifts"] > 1, period < 2 * n)
        example = self.main["examples"]["periodic_third_order_example"]
        self.assertEqual(example["minimal_period"], 2)
        self.assertEqual(example["minimum_cuts"], [0, 2, 4])
        self.assertEqual(example["return_phase_factorization"], "Pi=1+x^2+x^4")
        self.assertEqual(example["no_equivariant_pointing"], "2=0 mod 6 would be necessary")
        self.assertNotEqual(2 % 6, 0)

    def test_04_height_orbit_covariance_complement_and_aggregation(self) -> None:
        for n in range(1, 6):
            words = origin.balanced_words(n)
            direct = {}
            slices = [dict() for _ in range(2 * n)]
            for word in words:
                neg, pos, _, _, _, _ = origin.height_areas(word)
                direct[(neg, pos)] = direct.get((neg, pos), 0) + 1
                terms = origin.height_orbit_terms(word)
                self.assertEqual(terms, self.replay.orbit_terms(word))
                self.assertEqual(origin.height_orbit_terms(origin.rotate_right(word)),
                                 origin.shift_terms(terms))
                self.assertEqual(origin.height_orbit_terms(origin.complement(word)),
                                 tuple((r, p, m) for r, m, p in terms))
                for r, neg2, pos2 in terms:
                    key = (neg2, pos2)
                    slices[r][key] = slices[r].get(key, 0) + 1
            self.assertTrue(all(row == direct for row in slices))
            self.assertEqual(sum((p - m) * count for (m, p), count in direct.items()), 0)

    def test_05_main_band_closed_forms_and_base_polynomial(self) -> None:
        for n in range(2, 36):
            base = "0" * n + "1" * n
            base_terms = []
            for r in range(2 * n):
                word = origin.rotate_right(base, r)
                d = min(r, 2 * n - r)
                expected = ((n - d) ** 2, d ** 2, n * (2 * d - n),
                            (n - d) ** 2 + d ** 2, -(n - d), d)
                self.assertEqual(origin.height_areas(word), expected)
                base_terms.append((r, (n - d) ** 2, d ** 2))
                self.assertEqual(origin.height_orbit_terms(word),
                                 origin.shift_terms(tuple(base_terms[:r + 1]) +
                                                    tuple((s, (n - min(s, 2 * n - s)) ** 2,
                                                           min(s, 2 * n - s) ** 2)
                                                          for s in range(r + 1, 2 * n)), r))
            self.assertEqual(origin.height_orbit_terms(base), tuple(base_terms))
        band = self.main["main_band_certificate"]
        self.assertEqual(band["positions_checked"], 2548)
        self.assertEqual(band["area_formula"], "(A^-,A^+)=((n-d)^2,d^2)")
        self.assertEqual(self.main["examples"]["third_order_main_band_polynomial"],
                         "u^9+x^3*v^9+(x+x^5)*u^4*v+(x^2+x^4)*u*v^4")

    def test_06_boundary_scalarization_failures_and_alternating_family(self) -> None:
        for n in range(2, 36):
            base = "0" * n + "1" * n
            ordered = [origin.height_areas(origin.rotate_right(base, r))
                       for r in (0, 2 * n - 1, 2 * n - 2)]
            required = [n * n, 0, 1]
            for name in self.main["main_band_certificate"]["scalarizations_tested"]:
                values = [origin.immediate_scalar_values(areas)[name]
                          for areas in ordered]
                self.assertNotEqual(values, required, (n, name, values))
            word = "10" * n
            self.assertEqual(origin.minimal_rotation_period(word), 2)
            self.assertEqual(origin.minimum_cut_positions(word),
                             tuple(range(0, 2 * n, 2)))
            terms = origin.height_orbit_terms(word)
            self.assertEqual(terms[:2], ((0, 0, n), (1, n, 0)))
            factor = origin.geometric_factor(tuple(range(2 * n)), 2, 2 * n)
            self.assertEqual((factor["base_phases"], factor["lifts"]), ([0, 1], n))
        alternating = self.main["alternating_period_certificate"]
        self.assertEqual(alternating["orders_checked"], 49)
        self.assertIn("zeta^2 != 1", alternating["root_vanishing"])

    def test_07_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.serialized(self.independent), WITNESS.read_bytes())
        self.assertEqual(self.replay.serialized(self.main),
                         self.replay.serialized(self.independent))
        self.assertNotIn("typeb", self.replay.__dict__)
        boundary = self.main["evidence_boundary"]
        self.assertTrue(any("nontrivial rotation stabilizer" in text
                            for text in boundary["arbitrary_order_proved"]))
        self.assertTrue(any("orders one through eight" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("order fifty" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("No natural integer scalarization" in text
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
            with self.assertRaises(origin.VerificationError):
                origin.verify_witness(bad)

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
        for function, argument in ((origin.rotate_right, ""),
                                   (origin.minimum_cut_positions, "1111"),
                                   (origin.height_orbit_terms, "1111"),
                                   (origin.height_areas, "1111"),
                                   (origin.minimal_rotation_period, "1111")):
            with self.assertRaises(origin.VerificationError):
                function(argument)
        with self.assertRaises(origin.VerificationError):
            origin.geometric_factor((0, 2), 2, 6)
        with self.assertRaises(origin.VerificationError):
            origin.write_new({}, WITNESS)
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "new.json"
            origin.write_new({"integer": 1}, target)
            original = target.read_bytes()
            with self.assertRaises(origin.VerificationError):
                origin.write_new({"integer": 2}, target)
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
        theorem = (ROOT / "文档" / "定理" / "原点高度面积与周期稳定子.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第157轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理163.1", "定理163.2", "定理163.3", "定理163.4",
                       "163.5　实现", "非本原平衡字上不存在这种等变唯一指向",
                       "不宣称外部首创", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "候选选择与撤回", "经典背景不作首创声明",
                       "主带", "不开始第158轮", HASH):
            self.assertIn(phrase, log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T207", "id: T208", HASH,
                       "公开未检出"):
            self.assertIn(phrase, registry)
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 163 | [原点高度面积与周期稳定子]", theorem_index)
        self.assertIn("第157轮已经完成原点高度面积与周期稳定子关口",
                      (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        literature = (ROOT / "文档" / "文献.md").read_text(encoding="utf-8")
        self.assertIn("Banderier", literature)
        self.assertIn("公开未检出", literature)
        self.assertIn("第157轮聚焦验收记录",
                      (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读原点高度稳定子验证.py", test_readme)
        self.assertIn("test_第157轮.py", test_readme)

    def test_12_quick_entry_counts_registry_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读原点高度稳定子验证.py")', quick)
        self.assertIn('run("src/typeb/transport/astb_origin_height_stabilizer.py", "--verify")', quick)
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 229)
        self.assertEqual(registry["witness_hash_records_checked"], 223)
        self.assertEqual(registry["through_round"], 160)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(WITNESS.stat().st_size, 16790)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)


if __name__ == "__main__":
    unittest.main()
