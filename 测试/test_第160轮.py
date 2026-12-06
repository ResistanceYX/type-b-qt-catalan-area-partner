#!/usr/bin/env python3
"""第160轮：联合相位忘却、平衡拼接与任意阶本原碰撞。"""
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

from typeb.transport import astb_joint_phase_forgetting as joint

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "astb-joint-phase-forgetting.json"
VERIFIER = ROOT / "测试" / "只读联合相位忘却验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "astb_joint_phase_forgetting.py"
HASH = "82cb26df1604c989fe0eedf47dece3dbedf9ea0c9686ad936914a02baa5d41a9"
OLD_WITNESSES = {
    "见证/运输/astb-signed-height-orbit.json":
        "7b480dcb8debd15030e7fd22622edfab16d0e28559b3933483e3d4306ca5c6c1",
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


class Round160Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = joint.build_analysis()
        spec = importlib.util.spec_from_file_location("round160_independent_replay", VERIFIER)
        if spec is None or spec.loader is None:
            raise RuntimeError("cannot locate the independent replay module")
        cls.replay = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = cls.replay
        spec.loader.exec_module(cls.replay)
        cls.independent = cls.replay.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 47317)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        meta = self.main["metadata"]
        self.assertEqual((meta["round"], meta["section"]), (160, 166))
        self.assertEqual(meta["module"],
                         "src/typeb/transport/astb_joint_phase_forgetting.py")
        self.assertEqual(meta["witness"], "见证/运输/astb-joint-phase-forgetting.json")
        self.assertFalse(meta["target_file_read"])
        self.assertFalse(meta["solver_used"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])
        self.assertIn("no external first-discovery claim", meta["literature_status"])
        self.assertIn("first-return decomposition", meta["literature_reference"])
        self.assertEqual(self.main["summary"], {
            "exhaustive_orders": 8,
            "balanced_words_checked": 17576,
            "dyck_words_checked": 2055,
            "signed_orbit_terms_checked": 268284,
            "unordered_laurent_identity_checks": 17576,
            "legal_phase_area_terms_checked": 31042,
            "phased_orbit_decode_checks": 17576,
            "balanced_concatenation_pairs_checked": 784,
            "concatenated_height_terms_checked": 8288,
            "family_order_interval": [4, 50],
            "family_orders_checked": 47,
            "family_primitive_words_checked": 94,
            "family_word_bits_checked": 5076,
            "family_signed_orbit_terms_checked": 5076,
            "family_return_phase_area_terms_checked": 2256,
            "joint_collision_pairs_checked": 47,
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)

    def test_02_concatenation_height_additivity_and_no_endpoint_subtraction(self) -> None:
        certificate = self.main["concatenation_certificate"]
        self.assertEqual(certificate["balanced_concatenation_pairs_checked"], 784)
        self.assertEqual(certificate["concatenated_height_terms_checked"], 8288)
        self.assertEqual(certificate["merged_height_coefficients_checked"], 3020)
        self.assertEqual(certificate, self.independent["concatenation_certificate"])
        for p in range(1, 4):
            for q in range(1, 4):
                for left in joint.balanced_words(p):
                    for right in joint.balanced_words(q):
                        joined = left + right
                        expected = joint.merge_polynomials(
                            joint.height_polynomial(left), joint.height_polynomial(right))
                        self.assertEqual(joint.height_polynomial(joined), expected)
                        self.assertEqual(joint.height_polynomial(joined),
                                         self.replay.height_polynomial(joined))
                        self.assertEqual(sum(joint.height_profile(joined)[:-1]),
                                         sum(joint.height_profile(left)[:-1]) +
                                         sum(joint.height_profile(right)[:-1]))
        self.assertEqual(joint.height_polynomial("10"), ((0, 1), (1, 1)))
        self.assertEqual(joint.height_polynomial("1010"), ((0, 2), (1, 2)))
        self.assertIn("no -1 term", certificate["no_endpoint_subtraction_example"]["formula"])

    def test_03_unordered_conversion_legal_cuts_area_and_decoding(self) -> None:
        for n in range(1, 6):
            for word in joint.balanced_words(n):
                direct = joint.signed_orbit_direct(word)
                closed = joint.signed_orbit_from_profile(word)
                self.assertEqual(direct, closed)
                self.assertEqual(direct, self.replay.signed_orbit(word) if
                                 hasattr(self.replay, "signed_orbit") else
                                 self.replay.signed_orbit_direct(word))
                self.assertEqual(joint.decode_signed_orbit(direct), word)
                self.assertEqual(joint.unordered_from_orbit(direct),
                                 joint.unordered_from_height(word))
                legal = joint.return_phase_area_terms(word)
                self.assertEqual(legal, joint.legal_phase_area_bruteforce(word))
                self.assertEqual(legal, self.replay.return_phase_area_terms(word))
                self.assertEqual(tuple(phase for phase, _ in legal),
                                 joint.minimum_cut_positions(word))
                for phase, area in legal:
                    rotated = joint.rotate_left(word, phase)
                    self.assertTrue(joint.is_dyck(rotated))
                    self.assertEqual(area, joint.dyck_area(rotated))
                    self.assertEqual(area, self.replay.dyck_area(rotated))

    def test_04_family_closed_formulas_and_first_returns(self) -> None:
        for n in range(4, 21):
            first, second = joint.family_words(n)
            for word in (first, second):
                self.assertTrue(joint.is_dyck(word))
                self.assertEqual(joint.dyck_area(word), 4)
                self.assertEqual(sum(joint.height_profile(word)[:-1]), n + 8)
                self.assertEqual(joint.height_polynomial(word),
                                 joint.expected_family_height(n))
                self.assertEqual(joint.unordered_from_height(word),
                                 joint.expected_family_unordered(n))
                self.assertEqual(joint.return_phase_area_terms(word),
                                 joint.expected_family_phase_area(n))
                self.assertEqual(joint.first_return_components(word),
                                 ("10",) * (n - 4) + (word[-8:],))
                self.assertEqual(joint.minimal_rotation_period(word), 2 * n)
                self.assertEqual(joint.minimal_rotation_period(word),
                                 self.replay.minimal_rotation_period(word))
            self.assertEqual(joint.return_phase_area_terms(first),
                             joint.return_phase_area_terms(second))
            self.assertEqual(joint.unordered_from_height(first),
                             joint.unordered_from_height(second))

    def test_05_base_explicit_collision_and_phase_orbit_difference(self) -> None:
        certificate = self.main["examples"]["fourth_order_base_collision"]
        first, second = certificate["words"]
        self.assertEqual((first, second), ("11100100", "11011000"))
        self.assertEqual(certificate["height_polynomial"], [[0, 1], [1, 3], [2, 3], [3, 1]])
        self.assertEqual(certificate["unordered_laurent_polynomial"],
                         [[-12, 1], [-4, 3], [4, 3], [12, 1]])
        self.assertEqual(certificate["return_phase_area_terms"], [[0, 4]])
        first_orbit = joint.signed_orbit_direct(first)
        second_orbit = joint.signed_orbit_direct(second)
        self.assertEqual(first_orbit, (12, 4, -4, -12, -4, 4, -4, 4))
        self.assertEqual(second_orbit, (12, 4, -4, 4, -4, -12, -4, 4))
        self.assertEqual(tuple(a - b for a, b in zip(first_orbit, second_orbit)),
                         (0, 0, 0, -16, 0, 16, 0, 0))
        self.assertEqual(joint.unordered_from_orbit(first_orbit),
                         joint.unordered_from_orbit(second_orbit))
        self.assertNotEqual(first_orbit, second_orbit)
        self.assertEqual(joint.decode_signed_orbit(first_orbit), first)
        self.assertEqual(joint.decode_signed_orbit(second_orbit), second)
        self.assertTrue(certificate["joint_data_collide"])
        self.assertTrue(certificate["phased_orbits_distinguish"])

    def test_06_all_fifty_orders_primitive_joint_collision_phase_distinction(self) -> None:
        family = self.main["family_certificate"]
        self.assertEqual(family["orders_checked"], 47)
        self.assertEqual(family["primitive_words_checked"], 94)
        self.assertEqual(family["word_bits_checked"], 5076)
        self.assertEqual(family["return_phase_area_terms_checked"], 2256)
        self.assertEqual(family, self.independent["family_certificate"])
        for n in range(4, 51):
            row = joint.verify_family_order(n)
            first, second = joint.family_words(n)
            self.assertTrue(row["primitive_words"])
            self.assertTrue(row["joint_return_area_and_unordered_data_collide"])
            self.assertTrue(row["phased_orbits_distinguish"])
            self.assertEqual(row["minimum_rotation_periods"], [2 * n, 2 * n])
            self.assertEqual(row["first_return_component_lengths"], [2] * (n - 4) + [8])
            first_orbit = joint.signed_orbit_direct(first)
            second_orbit = joint.signed_orbit_direct(second)
            self.assertNotEqual(first_orbit, second_orbit)
            self.assertEqual(joint.unordered_from_orbit(first_orbit),
                             joint.unordered_from_orbit(second_orbit))

    def test_07_independent_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(self.independent, self.main)
        self.assertEqual(self.replay.canonical_bytes(self.independent), WITNESS.read_bytes())
        self.assertEqual(self.replay.canonical_bytes(self.main),
                         self.replay.canonical_bytes(self.independent))
        self.assertNotIn("typeb", self.replay.__dict__)
        boundary = self.main["evidence_boundary"]
        self.assertTrue(any("V_(ab)=V_a+V_b" in text
                            for text in boundary["arbitrary_order_proved"]))
        self.assertTrue(any("unique length-eight component" in text
                            for text in boundary["arbitrary_order_proved"]))
        self.assertTrue(any("orders one through eight" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("through order fifty" in text
                            for text in boundary["finite_computation_only"]))
        self.assertTrue(any("not a natural integer statistic" in text
                            for text in boundary["not_claimed"]))
        self.assertFalse(boundary["original_problem_solved"])

    def test_08_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(HASH, result.stdout)
            self.assertIn('"balanced_words_checked": 17576', result.stdout)
            self.assertIn('"joint_collision_pairs_checked": 47', result.stdout)
            self.assertIn('"target_file_read": false', result.stdout)
        wrong_hash = run_replay(expected_hash="0" * 64)
        self.assertNotEqual(wrong_hash.returncode, 0)
        self.assertIn("sha256 mismatch", wrong_hash.stderr)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["joint_collision_pairs_checked"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n", encoding="utf-8")
            result = run_replay(witness=bad, expected_hash=None)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("mismatch", result.stderr)
            with self.assertRaises(joint.VerificationError):
                joint.verify_witness(bad)

    def test_09_project_verify_optimized_refusal_invalid_inputs_and_no_overwrite(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"joint_collision_pairs_checked": 47', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        for function, argument in ((joint.rotate_left, ""),
                                   (joint.signed_orbit_direct, "1111"),
                                   (joint.signed_orbit_from_profile, "1111"),
                                   (joint.height_polynomial, "1111"),
                                   (joint.return_phase_area_terms, "1111"),
                                   (joint.minimal_rotation_period, "1111"),
                                   (joint.first_return_components, "01"),
                                   (joint.family_words, 3),
                                   (joint.expected_family_height, 3)):
            with self.assertRaises(joint.VerificationError):
                function(argument)
        for orbit in ((), (0, 0), (1, 0)):
            with self.assertRaises(joint.VerificationError):
                joint.decode_signed_orbit(orbit)
        with self.assertRaises(joint.VerificationError):
            joint.write_new({}, WITNESS)
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "new.json"
            joint.write_new({"integer": 1}, target)
            original = target.read_bytes()
            with self.assertRaises(joint.VerificationError):
                joint.write_new({"integer": 2}, target)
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
        self.assertNotIn("write_bytes(", verifier)
        self.assertNotIn("write_text(", verifier)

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
        theorem = (ROOT / "文档" / "定理" / "联合相位忘却本原碰撞.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第160轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理166.1", "定理166.2", "定理166.3", "166.4　实现",
                       "不宣称外部首创", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("复合断言故障", "任意阶证明与新增预测", "唯一见证与独立复核",
                       "不自行开始第161轮", HASH):
            self.assertIn(phrase, log)
        self.assertIn("当前正式成果到第161轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—167 节分别记录第 51—161 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 161", "id: T214", "id: T215", HASH, "公开未检出"):
            self.assertIn(phrase, registry)
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 166 | [联合相位忘却本原碰撞]", theorem_index)
        self.assertIn("107. 第160轮", theorem_index)
        self.assertIn("108. 每条主张", theorem_index)
        roadmap = (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8")
        self.assertIn("当前全局路线裁决（第160轮）", roadmap)
        self.assertIn("当前全局路线裁决（第159轮）", roadmap)
        self.assertIn("不得误减1", roadmap)
        literature = (ROOT / "文档" / "文献.md").read_text(encoding="utf-8")
        self.assertIn("第160轮", literature)
        self.assertIn("公开未检出", literature)
        self.assertIn("第160轮聚焦验收记录",
                      (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读联合相位忘却验证.py", test_readme)
        self.assertIn("test_第160轮.py", test_readme)

    def test_12_quick_entry_counts_registry_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160、161轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (89, 109, 1))
        self.assertIn('run("测试/只读联合相位忘却验证.py")', quick)
        self.assertIn('run("src/typeb/transport/astb_joint_phase_forgetting.py", "--verify")', quick)
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 231)
        self.assertEqual(registry["witness_hash_records_checked"], 225)
        self.assertEqual(registry["through_round"], 161)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(WITNESS.stat().st_size, 47317)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / name), expected, name)


if __name__ == "__main__":
    unittest.main()
