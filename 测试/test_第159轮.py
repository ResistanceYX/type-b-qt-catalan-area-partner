#!/usr/bin/env python3
"""第159轮：有符号高度轨道解码、根滤波与相位忘却边界。"""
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

from typeb.transport import astb_signed_height_orbit as signed

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "astb-signed-height-orbit.json"
VERIFIER = ROOT / "测试" / "只读有符号高度轨道验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "astb_signed_height_orbit.py"
HASH = "7b480dcb8debd15030e7fd22622edfab16d0e28559b3933483e3d4306ca5c6c1"
OLD_WITNESSES = {
    "见证/运输/astb-primitive-block-fiber.json":
        "f730b528e9b507cb05d1d5818cfce4e68c878bd791ec20c63a8b8b1eb25177d1",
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


class Round159Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = signed.build_analysis()
        spec = importlib.util.spec_from_file_location("round159_independent_replay", VERIFIER)
        if spec is None or spec.loader is None:
            raise RuntimeError("cannot locate the independent replay module")
        cls.replay = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = cls.replay
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 12266)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["section"]), (159, 165))
        self.assertEqual(meta["module"],
                         "src/typeb/transport/astb_signed_height_orbit.py")
        self.assertEqual(meta["witness"], "见证/运输/astb-signed-height-orbit.json")
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])
        self.assertIn("no external first-discovery claim", meta["literature_status"])
        self.assertIn("discrete Fourier inversion", meta["literature_reference"])
        self.assertEqual(self.main["summary"], {
            "exhaustive_orders": 8,
            "balanced_words_checked": 17576,
            "signed_orbit_terms_checked": 268284,
            "height_sum_identity_checks": 268284,
            "height_profile_recovery_checks": 268284,
            "bit_decoding_checks": 268284,
            "root_filter_coefficient_checks": 268284,
            "zero_sum_checks": 17576,
            "minus_one_root_checks": 17576,
            "complement_involution_checks": 17576,
            "primitive_block_lifts_checked": 17576,
            "primitive_orbit_terms_checked": 268284,
            "nonprimitive_words": 108,
            "periodic_orbit_terms_checked": 1524,
            "aggregate_zero_coefficient_checks": 72,
            "formula_orders": 50,
            "main_band_rotations_checked": 2550,
            "main_band_orbit_terms_checked": 171700,
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)

    def test_02_height_sum_profile_bit_decoding_and_complement(self) -> None:
        for n in range(1, 6):
            for word in signed.balanced_words(n):
                m = 2 * n
                direct = signed.signed_orbit(word)
                closed = signed.signed_orbit_from_profile(word)
                heights = signed.height_profile(word)
                self.assertEqual(direct, closed)
                self.assertEqual(closed, self.replay.signed_orbit(word))
                self.assertEqual(sum(closed), 0)
                self.assertEqual(closed[0], sum(heights[:-1]))
                self.assertEqual(signed.decode_signed_orbit(closed), word)
                self.assertEqual(signed.recovered_height_profile(closed), heights)
                self.assertEqual(signed.cyclic_difference(closed),
                                 tuple(m * step for step in signed.step_sequence(word)))
                self.assertEqual(signed.signed_orbit(signed.complement(word)),
                                 tuple(-value for value in closed))
                for phase, value in enumerate(closed):
                    self.assertEqual(value, sum(heights[:-1]) - m * heights[phase])

    def test_03_primitive_lifts_and_compatible_root_k_squared(self) -> None:
        for n in range(1, 7):
            for word in signed.balanced_words(n):
                block, period, lifts = signed.primitive_block(word)
                base = signed.signed_orbit(block)
                orbit = signed.signed_orbit(word)
                self.assertEqual((block, period, lifts), self.replay.primitive_block(word))
                self.assertEqual(block * lifts, word)
                self.assertEqual(signed.lift_signed_orbit(base, period, lifts), orbit)
                for root in (1, -1):
                    expected = (lifts * lifts * signed.evaluate_orbit(base, root)
                                if root ** period == 1 else 0)
                    self.assertEqual(signed.evaluate_orbit(orbit, root), expected)
        base = signed.signed_orbit("01")
        repeated = signed.signed_orbit("0101")
        self.assertEqual(base, (-1, 1))
        self.assertEqual(repeated, (-2, 2, -2, 2))
        self.assertEqual(signed.lift_signed_orbit(base, 2, 2), repeated)
        self.assertEqual(signed.evaluate_orbit(repeated, -1), -8)
        self.assertEqual(signed.evaluate_orbit(repeated, -1),
                         4 * signed.evaluate_orbit(base, -1))
        self.assertEqual(signed.evaluate_at_i(repeated), [0, 0])

    def test_04_main_band_sawtooth_rotation_and_minus_one(self) -> None:
        certificate = self.main["main_band_certificate"]
        self.assertEqual(certificate["orders_checked"], 50)
        self.assertEqual(certificate["rotations_checked"], 2550)
        self.assertEqual(certificate["orbit_terms_checked"], 171700)
        self.assertEqual(certificate, self.independent["main_band_certificate"])
        for n in range(1, 13):
            m = 2 * n
            base_word = "0" * n + "1" * n
            base = signed.signed_orbit(base_word)
            expected_base = tuple(n * (2 * min(r, m - r) - n) for r in range(m))
            self.assertEqual(base, expected_base)
            self.assertEqual(signed.evaluate_orbit(base, -1), n * ((-1) ** n - 1))
            for rotation in range(m):
                actual = signed.signed_orbit(signed.rotate_right(base_word, rotation))
                expected = tuple(base[(phase - rotation) % m] for phase in range(m))
                self.assertEqual(actual, expected)
                self.assertEqual(signed.evaluate_orbit(actual, -1),
                                 ((-1) ** rotation) * n * ((-1) ** n - 1))
        self.assertEqual(signed.signed_orbit("000111"), (-9, -3, 3, 9, 3, -3))
        self.assertEqual(signed.evaluate_orbit(signed.signed_orbit("000111"), -1), -6)

    def test_05_fourth_order_legal_unordered_low_root_collision(self) -> None:
        certificate = self.main["examples"]["fourth_order_phase_forgetting_collision"]
        first, second = certificate["words"]
        self.assertEqual((first, second), ("11100100", "11011000"))
        orbits = []
        for word in (first, second):
            orbit = signed.signed_orbit(word)
            orbits.append(orbit)
            self.assertEqual(signed.decode_signed_orbit(orbit), word)
            legal = [(phase, *signed.height_areas(signed.rotate_right(word, -phase)))
                     for phase in range(8)
                     if signed.height_areas(signed.rotate_right(word, -phase))[0] == 0]
            self.assertEqual(legal, [(0, 0, 12)])
            self.assertEqual((legal[0][2] - 4) // 2, 4)
            self.assertEqual(signed.unphased_multiset(orbit),
                             [[-12, 1], [-4, 3], [4, 3], [12, 1]])
            self.assertEqual(signed.evaluate_orbit(orbit, 1), 0)
            self.assertEqual(signed.evaluate_orbit(orbit, -1), 0)
        self.assertNotEqual(orbits[0], orbits[1])
        self.assertEqual(tuple(a - b for a, b in zip(*orbits)),
                         (0, 0, 0, -16, 0, 16, 0, 0))
        self.assertEqual(signed.evaluate_at_i(orbits[0]), [16, 16])
        self.assertEqual(signed.evaluate_at_i(orbits[1]), [16, -16])
        self.assertEqual(certificate["root_i_difference_real_imag"], [0, 32])
        self.assertEqual(certificate["unphased_laurent_polynomial"],
                         "y^-12+3*y^-4+3*y^4+y^12")
        self.assertTrue(certificate["phased_orbits_distinguish"])
        self.assertTrue(certificate["unordered_laurent_data_collide"])
        self.assertTrue(certificate["low_roots_collide"])
        self.assertTrue(certificate["fourth_root_distinguishes"])

    def test_06_exact_root_filter_at_i_and_low_roots(self) -> None:
        for n in (2, 4):
            m = 2 * n
            for word in signed.balanced_words(n):
                orbit = signed.signed_orbit(word)
                left = signed.multiply_one_plus_i(signed.evaluate_at_i(orbit))
                right = [m * value for value in signed.evaluate_steps_at_i(word)]
                self.assertEqual(left, right, word)
                self.assertEqual(left, self.replay.multiply_one_plus_i(
                    self.replay.evaluate_at_i(self.replay.signed_orbit(word))))
                alternating_steps = sum(step * (-1) ** phase for phase, step in
                                        enumerate(signed.step_sequence(word)))
                alternating_ones = sum(int(bit) * (-1) ** phase
                                       for phase, bit in enumerate(word))
                self.assertEqual(2 * signed.evaluate_orbit(orbit, -1),
                                 m * alternating_steps)
                self.assertEqual(signed.evaluate_orbit(orbit, -1),
                                 m * alternating_ones)
                self.assertEqual(signed.evaluate_orbit(orbit, 1), 0)

    def test_07_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.canonical_bytes(self.independent), WITNESS.read_bytes())
        self.assertEqual(self.replay.canonical_bytes(self.main),
                         self.replay.canonical_bytes(self.independent))
        self.assertNotIn("typeb", self.replay.__dict__)
        boundary = self.main["evidence_boundary"]
        self.assertTrue(any("decodes every bit" in text
                            for text in boundary["arbitrary_order_proved"]))
        self.assertTrue(any("k^2*S_b" in text
                            for text in boundary["arbitrary_order_proved"]))
        self.assertTrue(any("orders one through eight" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("order fifty" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("not compression, naturalness" in text
                            for text in boundary["not_claimed"]))
        self.assertTrue(any("not a general claim" in text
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
            with self.assertRaises(signed.VerificationError):
                signed.verify_witness(bad)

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
        for function, argument in ((signed.rotate_right, ""),
                                   (signed.signed_orbit, "1111"),
                                   (signed.signed_orbit_from_profile, "1111"),
                                   (signed.step_sequence, "1111"),
                                   (signed.minimal_rotation_period, "1111"),
                                   (signed.primitive_block, "1111"),
                                   (signed.complement, "1111")):
            with self.assertRaises(signed.VerificationError):
                function(argument)
        for orbit in ((), (0, 0), (1, 0)):
            with self.assertRaises(signed.VerificationError):
                signed.decode_signed_orbit(orbit)
        with self.assertRaises(signed.VerificationError):
            signed.recovered_height_profile((1, 0))
        with self.assertRaises(signed.VerificationError):
            signed.evaluate_orbit((1, 2), 0)
        with self.assertRaises(signed.VerificationError):
            signed.evaluate_at_i((1, 2))
        with self.assertRaises(signed.VerificationError):
            signed.lift_signed_orbit((), 2, 1)
        with self.assertRaises(signed.VerificationError):
            signed.write_new({}, WITNESS)
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "new.json"
            signed.write_new({"integer": 1}, target)
            original = target.read_bytes()
            with self.assertRaises(signed.VerificationError):
                signed.write_new({"integer": 2}, target)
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
        theorem = (ROOT / "文档" / "定理" / "有符号高度轨道解码.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第159轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理165.1", "定理165.2", "定理165.3", "定理165.4",
                       "定理165.5", "165.5　实现", "不宣称外部首创", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("起点与问题收窄", "探索计算与索引纠错", "相位忘却的概念纠偏",
                       "任意阶证明与新增预测", "不开始第160轮", HASH):
            self.assertIn(phrase, log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T211", "id: T212", "id: T213",
                       HASH, "公开未检出"):
            self.assertIn(phrase, registry)
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 165 | [有符号高度轨道解码]", theorem_index)
        self.assertIn("106. 第159轮", theorem_index)
        self.assertIn("108. 每条主张", theorem_index)
        roadmap = (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8")
        self.assertIn("当前全局路线裁决（第159轮）", roadmap)
        self.assertIn("正确因子是 \\(k^2\\)", roadmap)
        literature = (ROOT / "文档" / "文献.md").read_text(encoding="utf-8")
        self.assertIn("离散Fourier反演", literature)
        self.assertIn("公开检索未检出", literature)
        self.assertIn("第159轮聚焦验收记录",
                      (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读有符号高度轨道验证.py", test_readme)
        self.assertIn("test_第159轮.py", test_readme)

    def test_12_quick_entry_counts_registry_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读有符号高度轨道验证.py")', quick)
        self.assertIn('run("src/typeb/transport/astb_signed_height_orbit.py", "--verify")', quick)
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 229)
        self.assertEqual(registry["witness_hash_records_checked"], 223)
        self.assertEqual(registry["through_round"], 160)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(WITNESS.stat().st_size, 12266)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)


if __name__ == "__main__":
    unittest.main()
