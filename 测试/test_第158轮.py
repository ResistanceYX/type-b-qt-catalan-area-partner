#!/usr/bin/env python3
"""第158轮：合法高度纤维坍缩、本原块提升与根滤波下降。"""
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

from typeb.transport import astb_primitive_block_fiber as primitive

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "astb-primitive-block-fiber.json"
VERIFIER = ROOT / "测试" / "只读本原块合法纤维验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "astb_primitive_block_fiber.py"
HASH = "f730b528e9b507cb05d1d5818cfce4e68c878bd791ec20c63a8b8b1eb25177d1"
OLD_WITNESSES = {
    "见证/运输/astb-origin-height-stabilizer.json":
        "af48b9630af9a167a17d36c6db4241767bbb8ac0f89c2a6c1dd148b0ccd0e139",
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


class Round158Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = primitive.build_analysis()
        spec = importlib.util.spec_from_file_location("round158_independent_replay", VERIFIER)
        if spec is None or spec.loader is None:
            raise RuntimeError("cannot locate the independent replay module")
        cls.replay = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = cls.replay
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 10287)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["section"]), (158, 164))
        self.assertEqual(meta["module"],
                         "src/typeb/transport/astb_primitive_block_fiber.py")
        self.assertEqual(meta["witness"], "见证/运输/astb-primitive-block-fiber.json")
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])
        self.assertIn("no external first-discovery claim", meta["literature_status"])
        self.assertIn("Owczarek", meta["literature_reference"])
        self.assertEqual(self.main["summary"], {
            "exhaustive_orders": 8,
            "balanced_words_checked": 17576,
            "height_orbit_terms_checked": 268284,
            "legal_fiber_terms_checked": 31042,
            "dyck_height_area_identity_checks": 31042,
            "primitive_block_lifts_checked": 17576,
            "nonprimitive_words": 108,
            "periodic_orbit_terms_checked": 1524,
            "legal_rotation_block_checks": 30842,
            "compatible_root_filter_checks": 35152,
            "nontrivial_compatible_root_filter_checks": 216,
            "formula_orders": 50,
            "main_band_positions_checked": 2548,
            "mountain_block_pairs_checked": 207,
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)

    def test_02_dyck_height_identity_and_zero_negative_support(self) -> None:
        for n in range(1, 7):
            for word in primitive.balanced_words(n):
                cuts = primitive.minimum_cut_positions(word)
                terms = primitive.orbit_terms(word)
                legal = primitive.legal_slice(terms)
                cyclic = primitive.cyclic_area(word)
                self.assertEqual(tuple(term[0] for term in legal), cuts)
                self.assertEqual(legal, tuple((cut, 0, 2 * cyclic + n)
                                              for cut in cuts))
                self.assertEqual(cuts, self.replay.cuts(word))
                for phase, negative, positive in legal:
                    rotated = primitive.rotate_right(word, -phase)
                    area = primitive.dyck_area(rotated)
                    self.assertEqual((negative, positive), (0, 2 * area + n))
                    self.assertEqual(area, cyclic)
                    self.assertEqual(area, self.replay.dyck_area(rotated))
                    self.assertEqual(primitive.height_areas(rotated),
                                     self.replay.areas(rotated))

    def test_03_primitive_block_full_orbit_cut_return_and_area_lifts(self) -> None:
        for n in range(1, 7):
            for word in primitive.balanced_words(n):
                block, period, lifts = primitive.primitive_block(word)
                self.assertEqual((block, period, lifts), self.replay.primitive(word))
                self.assertEqual(block * lifts, word)
                self.assertEqual(period * lifts, 2 * n)
                self.assertEqual(primitive.minimal_rotation_period(block), period)
                base_terms = primitive.orbit_terms(block)
                terms = primitive.orbit_terms(word)
                base_cuts = primitive.minimum_cut_positions(block)
                cuts = primitive.minimum_cut_positions(word)
                self.assertEqual(primitive.lifted_terms(base_terms, period, lifts), terms)
                self.assertEqual(primitive.lifted_phases(base_cuts, period, lifts), cuts)
                self.assertEqual(len(cuts), lifts * len(base_cuts))
                self.assertEqual(primitive.cyclic_area(word),
                                 lifts * primitive.cyclic_area(block))
                for cut in base_cuts:
                    base_legal = primitive.rotate_right(block, -cut)
                    lifted_legal = primitive.rotate_right(word, -cut)
                    self.assertEqual(lifted_legal, base_legal * lifts)
                    self.assertEqual(primitive.dyck_area(lifted_legal),
                                     lifts * primitive.dyck_area(base_legal))
                    self.assertEqual(primitive.return_count(lifted_legal),
                                     lifts * primitive.return_count(base_legal))
                    self.assertEqual(primitive.return_count(lifted_legal), len(cuts))

    def test_04_compatible_roots_and_legal_slice_sparse_collapse(self) -> None:
        for n in range(1, 7):
            for word in primitive.balanced_words(n):
                block, period, lifts = primitive.primitive_block(word)
                terms = primitive.orbit_terms(word)
                base_terms = primitive.orbit_terms(block)
                cuts = primitive.minimum_cut_positions(word)
                base_cuts = primitive.minimum_cut_positions(block)
                for root in (1, -1):
                    self.assertEqual(primitive.evaluated_terms(terms, root),
                                     primitive.evaluated_terms(base_terms, root,
                                                               lifts, lifts))
                    self.assertEqual(primitive.evaluated_phases(cuts, root),
                                     lifts * primitive.evaluated_phases(base_cuts, root))
                    self.assertEqual(primitive.evaluated_terms(terms, root),
                                     self.replay.evaluate(terms, root))
                legal = primitive.legal_slice(terms)
                positive = 2 * primitive.cyclic_area(word) + n
                sparse = primitive.evaluated_terms(legal, -1)
                expected = ([0, positive, primitive.evaluated_phases(cuts, -1)],)
                self.assertEqual(sparse, expected)

    def test_05_main_band_and_repeated_mountain_formulas(self) -> None:
        certificate = self.main["main_band_certificate"]
        self.assertEqual(certificate["orders_checked"], 49)
        self.assertEqual(certificate["positions_checked"], 2548)
        self.assertEqual(certificate, self.replay.main_band_certificate())
        for n in range(2, 13):
            base = "0" * n + "1" * n
            for r in range(2 * n):
                word = primitive.rotate_right(base, r)
                phase = (n + r) % (2 * n)
                self.assertEqual(primitive.legal_slice(primitive.orbit_terms(word)),
                                 ((phase, 0, n * n),))
                self.assertEqual(primitive.cyclic_area(word), n * (n - 1) // 2)
        mountain = self.main["mountain_block_certificate"]
        self.assertEqual(mountain["block_pairs_checked"], 207)
        self.assertEqual(mountain, self.replay.mountain_block_certificate())
        pairs = 0
        for a in range(1, 16):
            base = "0" * a + "1" * a
            for lifts in range(1, 15 // a + 1):
                word = base * lifts
                cuts = tuple(a + 2 * a * j for j in range(lifts))
                self.assertEqual(primitive.minimum_cut_positions(word), cuts)
                self.assertEqual(primitive.cyclic_area(word),
                                 lifts * a * (a - 1) // 2)
                self.assertEqual(primitive.legal_slice(primitive.orbit_terms(word)),
                                 tuple((cut, 0, lifts * a * a) for cut in cuts))
                self.assertEqual(primitive.evaluated_phases(cuts, -1),
                                 lifts * ((-1) ** a))
                pairs += 1
        self.assertEqual(pairs, 45)

    def test_06_two_return_example_and_exact_incompatible_root(self) -> None:
        example = self.main["examples"]["two_return_primitive_block"]
        self.assertEqual(example["primitive_block"], "110010")
        self.assertEqual(example["word"], "110010110010")
        self.assertEqual(example["base_cuts"], [0, 4])
        self.assertEqual(example["lifted_cuts"], [0, 4, 6, 10])
        self.assertEqual((example["base_cyclic_area"], example["lifted_cyclic_area"]),
                         (1, 2))
        self.assertEqual((example["base_return_count"], example["lifted_return_count"]),
                         (2, 4))
        block = "110010"
        word = block * 2
        terms = primitive.orbit_terms(word)
        base_terms = primitive.orbit_terms(block)
        self.assertEqual(primitive.legal_slice(terms),
                         ((0, 0, 10), (4, 0, 10), (6, 0, 10), (10, 0, 10)))
        self.assertEqual(primitive.evaluated_phases((0, 4, 6, 10), -1), 4)
        self.assertEqual(primitive.evaluated_terms(terms, -1),
                         primitive.evaluated_terms(base_terms, -1, 2, 2))
        phases = (0, 4, 6, 10)
        gaussian = [0, 0, 0, 0]
        for phase in phases:
            gaussian[phase % 4] += 1
        self.assertEqual(gaussian[0] - gaussian[2], 0)
        self.assertEqual(gaussian[1] - gaussian[3], 0)
        self.assertEqual((-1) ** 6, 1)
        self.assertNotEqual(1j ** 6, 1)
        self.assertIn("otherwise H_w(zeta,U,V)=0", example["full_root_descent"])

    def test_07_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.serialized(self.independent), WITNESS.read_bytes())
        self.assertEqual(self.replay.serialized(self.main),
                         self.replay.serialized(self.independent))
        self.assertNotIn("typeb", self.replay.__dict__)
        boundary = self.main["evidence_boundary"]
        self.assertTrue(any("zero-negative-area support" in text
                            for text in boundary["arbitrary_order_proved"]))
        self.assertTrue(any("orders one through eight" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("order fifty" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("not a new complete coordinate" in text
                            for text in boundary["not_claimed"]))
        self.assertTrue(any("Nonvanishing" in text for text in boundary["not_claimed"]))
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
            with self.assertRaises(primitive.VerificationError):
                primitive.verify_witness(bad)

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
        for function, argument in ((primitive.rotate_right, ""),
                                   (primitive.minimum_cut_positions, "1111"),
                                   (primitive.orbit_terms, "1111"),
                                   (primitive.height_areas, "1111"),
                                   (primitive.minimal_rotation_period, "1111"),
                                   (primitive.primitive_block, "1111")):
            with self.assertRaises(primitive.VerificationError):
                function(argument)
        with self.assertRaises(primitive.VerificationError):
            primitive.legal_slice(())
        with self.assertRaises(primitive.VerificationError):
            primitive.evaluated_terms(((0, 0, 1),), 0)
        with self.assertRaises(primitive.VerificationError):
            primitive.write_new({}, WITNESS)
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "new.json"
            primitive.write_new({"integer": 1}, target)
            original = target.read_bytes()
            with self.assertRaises(primitive.VerificationError):
                primitive.write_new({"integer": 2}, target)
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
        theorem = (ROOT / "文档" / "定理" / "本原块提升与合法纤维.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第158轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理164.1", "定理164.2", "定理164.3", "定理164.4",
                       "164.4　实现", "没有新增双变量信息", "不宣称外部首创", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("起点与候选撤回", "合法纤维的精确坍缩",
                       "本原块提升与根滤波下降", "不开始第159轮", HASH):
            self.assertIn(phrase, log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T209", "id: T210", HASH,
                       "公开未检出"):
            self.assertIn(phrase, registry)
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 164 | [本原块提升与合法纤维]", theorem_index)
        self.assertIn("第158轮已经完成非指向型合法纤维与旋转本原块关口",
                      (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        literature = (ROOT / "文档" / "文献.md").read_text(encoding="utf-8")
        self.assertIn("Owczarek", literature)
        self.assertIn("公开检索未检出", literature)
        self.assertIn("第158轮聚焦验收记录",
                      (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读本原块合法纤维验证.py", test_readme)
        self.assertIn("test_第158轮.py", test_readme)

    def test_12_quick_entry_counts_registry_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读本原块合法纤维验证.py")', quick)
        self.assertIn('run("src/typeb/transport/astb_primitive_block_fiber.py", "--verify")', quick)
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 229)
        self.assertEqual(registry["witness_hash_records_checked"], 223)
        self.assertEqual(registry["through_round"], 160)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(WITNESS.stat().st_size, 10287)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)


if __name__ == "__main__":
    unittest.main()
