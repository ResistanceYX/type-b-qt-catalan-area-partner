#!/usr/bin/env python3
"""Round 219 focused acceptance for area-seven nonbinary full-signature fibers."""
from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import yaml

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from typeb.transport import area_seven_descent_set_nonbinary as transport
from typeb.transport import area_seven_loss_family_completeness as previous
from typeb.transport import area_three_quadruple_padding_saturation as lower_bound

WITNESS = ROOT / "见证/运输/area-seven-descent-set-nonbinary.json"
INDEPENDENT = ROOT / "测试/只读面积七非二元碰撞验证.py"
EXPECTED_SIZE = 444874
EXPECTED_SHA256 = "bb7ae82450577d5405c98f05a787155cb43981a9a5505bca8a89bc597f3648ce"
MAIN_SHA256 = "0c0cfe2b044b5dfaa3e90945bd092824de9a92d6119d4e11b9c821ea2f6c585f"
INDEPENDENT_SHA256 = "03db842a411db447340eb91a838edfb70755b57bef95a08577076dae83f5329b"
ROUND218_SHA256 = "25cb5dbb8384b844856842341327c05c9be7d5fd585de8a76750e07db902a908"
ROUND218_MAIN_SHA256 = "06f4b86db296b6ebee21474abbb883ddae7cd46979b9c29485c7dfbca3bd8e02"
ROUND218_INDEPENDENT_SHA256 = "fbf23cc4dcc10b5d060e7653752d1a15e717d4ac632afca88893583bb01e2ef5"


def run_python(*arguments: str, optimized: bool = False) -> subprocess.CompletedProcess:
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(SRC) + (
        os.pathsep + environment["PYTHONPATH"] if environment.get("PYTHONPATH") else "")
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    command = [sys.executable, "-W", "error"]
    if optimized:
        command.append("-O")
    command.extend(arguments)
    return subprocess.run(command, cwd=ROOT, env=environment, capture_output=True, check=False)


class Round219AreaSevenNonbinaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        transport.validate_against_round218()
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (219, 225))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round218_witness_sha256"], ROUND218_SHA256)

    def test_02_main_optimized_and_independent_normal_optimized_byte_replays(self) -> None:
        commands = [("-m", "typeb.transport.area_seven_descent_set_nonbinary")]
        for arguments in commands:
            done = run_python(*arguments, optimized=True)
            self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
            self.assertEqual(done.stdout, self.raw)
            self.assertEqual(done.stderr, b"")
        for optimized in (False, True):
            with self.subTest(independent_optimized=optimized):
                done = run_python("测试/只读面积七非二元碰撞验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)
        source = INDEPENDENT.read_text(encoding="utf-8")
        imported = set()
        for node in ast.walk(ast.parse(source)):
            if isinstance(node, ast.Import):
                imported.update(alias.name.split(".")[0] for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        self.assertLessEqual(imported, {"__future__", "collections", "functools", "json", "math", "sys"})
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        for forbidden in ("open(", "Path(", "read_bytes(", "read_text(",
                          "write_bytes(", "write_text("):
            self.assertNotIn(forbidden, source)
        for text in ("def area_seven_loss_partitions", "def word_from_reading",
                     "def components_from_reading", "def decode_area_seven_signature",
                     "def complete_census", "def build_analysis",
                     "sys.stdout.buffer.write"):
            self.assertIn(text, source)

    def test_03_uniform_zero_even_formulas_match_actual_words(self) -> None:
        self.assertEqual(transport.FAMILIES, previous.FAMILIES)
        for n in list(range(3, 23)) + [50, 1000]:
            for family in transport.FAMILIES:
                reading = previous.representative_reading(n, family)
                if reading is None:
                    continue
                with self.subTest(n=n, family=family):
                    record = previous.record_from_reading(n, reading, False)
                    self.assertEqual(transport.signature_from_reading(n, reading),
                                     tuple(record["descent_positions"]))
                    zero, even = transport.components_from_reading(n, reading)
                    recovered = transport.odd_zero_rows(n, record["descent_positions"])
                    self.assertEqual(recovered, sorted(zero))
                    self.assertEqual(set(record["descent_positions"]) & set(range(2, 2*n, 2)), even)
        self.assertEqual(transport.components_from_reading(12, (transport.X, ())),
                         ({9, 10, 11}, {22}))

    def test_04_symbolic_template_counts_and_maximum_fiber_formula(self) -> None:
        expected_nonbinary = [0, 0, 0, 0, 0, 0, 1, 1, 3, 7, 11, 12, 16, 20, 24, 28]
        self.assertEqual([transport.nonbinary_count(n) for n in range(1, 17)], expected_nonbinary)
        self.assertEqual([transport.maximum_fiber_size(n) for n in range(1, 17)],
                         [0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4])
        for n in transport.FORMULA_REPLAY_ORDERS:
            with self.subTest(n=n):
                row = transport.formula_replay(n)
                self.assertEqual(row["arithmetic_nonbinary_key_count"], transport.nonbinary_count(n))
                self.assertEqual(row["HHH_key_count"], transport.hhh_count(n))
                self.assertEqual(row["SSS_key_count"], transport.sss_count(n))
                self.assertEqual(row["HHT_key_count"], int(n >= 9))
                self.assertEqual(row["HHHH_key_count"], int(n >= 12))
                self.assertFalse(row["complete_area_seven_fiber_enumerated"])
                self.assertFalse(row["total_key_count_computed"])
        self.assertEqual(transport.nonbinary_count(1000), 3964)
        self.assertEqual(transport.maximum_fiber_size(1000), 4)
        self.assertEqual(len(transport.expected_nonbinary_specs(12)), 12)
        self.assertEqual(sum(len(s["members"]) == 4 for s in transport.expected_nonbinary_specs(12)), 1)

    def test_05_complete_finite_censuses_and_decoder_scope(self) -> None:
        rows = self.result["complete_finite_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 17)))
        self.assertEqual([row["complete_area_seven_actual_path_count"] for row in rows],
                         [transport.EXPECTED_PATH_COUNTS[n] for n in range(1, 17)])
        self.assertEqual(sum(row["complete_area_seven_actual_path_count"] for row in rows), 75102)
        self.assertEqual([row["finite_collision_key_count"] for row in rows],
                         list(transport.EXPECTED_FINITE_COLLISION_KEYS))
        self.assertEqual([row["finite_nonbinary_key_count"] for row in rows],
                         [transport.EXPECTED_NONBINARY_COUNTS[n] for n in range(1, 17)])
        self.assertEqual([row["finite_maximum_fiber_size"] for row in rows],
                         list(transport.EXPECTED_MAXIMUM_FIBERS))
        self.assertEqual(sum(row["finite_collision_key_count"] for row in rows), 3446)
        self.assertEqual(sum(row["finite_nonbinary_key_count"] for row in rows), 123)
        self.assertEqual(sum(row["finite_low_mixed_binary_key_count"] for row in rows), 60)
        for row in rows:
            self.assertTrue(row["every_collision_signature_decoded_exactly_in_this_finite_census"])
            self.assertTrue(row["finite_evidence_not_the_arbitrary_order_proof"])
            self.assertFalse(row["all_binary_fibers_classified_at_arbitrary_order"])
            for fiber in row["nonbinary_fibers"] + row["low_mixed_binary_fibers"]:
                self.assertGreaterEqual(fiber["fiber_size"], 2)
                self.assertEqual(len(fiber["words"]), len(set(fiber["words"])))
                self.assertTrue(fiber["strict_inverse_checked_for_every_member"])
                decoded = transport.decode_area_seven_signature(row["order"], fiber["descent_positions"])
                self.assertEqual([transport.reading_json(r) for r in decoded], fiber["readings"])

    def test_06_nonbinary_templates_and_low_mixed_binary_templates(self) -> None:
        for n in (6, 7, 8, 9, 10, 11, 12, 16, 22, 50, 1000):
            with self.subTest(n=n):
                nonbinary = transport.expected_nonbinary_fibers(n, n <= 22)
                self.assertEqual(len(nonbinary), transport.nonbinary_count(n))
                signatures = [tuple(row["descent_positions"]) for row in nonbinary]
                self.assertEqual(len(signatures), len(set(signatures)))
                self.assertTrue(all(row["fiber_size"] >= 3 for row in nonbinary))
                low = transport.expected_low_mixed_fibers(n, n <= 22)
                expected_low_count = 0 if n < 6 else 2 if n == 6 else 5 if n <= 8 else 6
                self.assertEqual(len(low), expected_low_count)
                self.assertTrue(all(row["fiber_size"] == 2 for row in low))
                kinds = {row["kind"].split("_n=", 1)[0] for row in low}
                self.assertLessEqual(kinds, {"SV", "SW", "AD_terminal_core", "AD_terminal_221", "DV", "DS"})
        summary = self.result["summary"]
        self.assertEqual(summary["finite_nonbinary_path_total"], 374)
        self.assertEqual(summary["finite_low_mixed_binary_key_total"], 60)

    def test_07_formula_and_higher_order_representative_replays(self) -> None:
        formulas = self.result["closed_form_nonbinary_replays"]
        self.assertEqual(len(formulas), 28)
        self.assertEqual([row["order"] for row in formulas],
                         list(transport.FORMULA_REPLAY_ORDERS))
        self.assertEqual([row["order"] for row in formulas[-3:]], [50, 100, 1000])
        replays = self.result["higher_order_representative_replays"]
        self.assertEqual([row["order"] for row in replays],
                         list(transport.REPRESENTATIVE_REPLAY_ORDERS))
        self.assertEqual(sum(row["selected_nonbinary_fiber_count"] for row in replays), 120)
        for row in replays:
            self.assertEqual(row["strict_inverse_checked"], row["order"] <= 22)
            self.assertFalse(row["complete_area_seven_fiber_enumerated"])
            self.assertFalse(row["all_nonbinary_fibers_entity_materialized"])
            for fiber in row["selected_nonbinary_fibers"] + row["all_six_low_mixed_binary_fibers"]:
                self.assertEqual(fiber["strict_inverse_checked_for_every_member"], row["order"] <= 22)
        self.assertEqual(transport.representative_replay(50)["selected_nonbinary_fiber_count"], 15)

    def test_08_arbitrary_order_theorem_scope_and_previous_lower_bound(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("at most two", theorem["single_token_lemma"])
        self.assertIn("S1 for n>=7", theorem["S_two_token_classification"])
        self.assertIn("S2 for n>=9", theorem["S_two_token_classification"])
        self.assertIn("does not classify all H-H", theorem["scope_boundary"])
        self.assertIn("n=3,4,5", theorem["nonbinary_classification_and_exact_maximum"])
        self.assertFalse(theorem["all_binary_fibers_classified"])
        self.assertFalse(theorem["total_key_count_formula_claimed"])
        self.assertFalse(theorem["round217_lower_bound_changed"])
        for n, area in ((13, 5), (13, 7), (17, 7), (21, 7)):
            self.assertEqual(lower_bound.lower_bound_pair(n, area), previous.previous.lower_bound_pair(n, area))
        self.assertEqual(lower_bound.lower_bound_pair(13, 5), (12, 12))

    def test_09_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        with mock.patch.object(transport, "build_analysis", return_value=self.result):
            report = transport.verify_witness(WITNESS)
            self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                             (EXPECTED_SIZE, EXPECTED_SHA256, True))
            with self.assertRaises(Exception):
                transport.main(["--write-new"])
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)
        with tempfile.TemporaryDirectory(prefix="round219-test-") as temporary:
            root = Path(temporary)
            same = root / "same.json"
            same.write_bytes(self.raw)
            with self.assertRaises(Exception):
                transport.write_new(self.result, same)
            self.assertEqual(same.read_bytes(), self.raw)
            fresh = root / "fresh.json"
            transport.write_new(self.result, fresh)
            self.assertEqual(fresh.read_bytes(), self.raw)
            tampered = json.loads(self.raw)
            tampered["summary"]["arbitrary_order_all_binary_collisions_classified"] = True
            broken = root / "broken.json"
            broken.write_bytes(transport.canonical_bytes(tampered))
            with mock.patch.object(transport, "build_analysis", return_value=self.result):
                with self.assertRaises(Exception):
                    transport.verify_witness(broken)
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)

    def test_10_registry_navigation_theorem_log_and_reproduction(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 220)
        self.assertEqual(len(registry["claims"]), 121)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(399, 403):
            claim = claims[f"T{number}"]
            self.assertIn("第225", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        self.assertEqual(registry["claims"][-1]["id"], "T407")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第219轮", "面积7", "421", "非二元", "4n-36"):  # current navigation total
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积七非二元碰撞.md",
                         "思维过程/第219轮-2026-12-10.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("219", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积七非二元碰撞.md",
                         "思维过程/第219轮-2026-12-10.md"):
            self.assertIn("area-seven-descent-set-nonbinary.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积七非二元碰撞.md").read_text(encoding="utf-8")
        for text in ("75102", "3446", "374", "四元", "4n-36", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T399", index)
        self.assertIn("T402", index)
        log = (ROOT / "思维过程/第219轮-2026-12-10.md").read_text(encoding="utf-8")
        for text in ("三连链", "非法字符串转义", "60", "缺函数", "不得外推"):
            self.assertIn(text, log)

    def test_11_stop_boundary_and_frozen_file_identities(self) -> None:
        summary = self.result["summary"]
        for field in ("arbitrary_order_all_binary_collisions_classified",
                      "arbitrary_order_total_key_count_formula_claimed",
                      "round217_lower_bound_changed",
                      "natural_area_partner_constructed",
                      "actual_individual_second_exponent_constructed",
                      "arbitrary_order_actual_saved_target_constructed",
                      "complete_target_decomposition_constructed",
                      "original_problem_solved"):
            self.assertFalse(summary[field], field)
        metadata = self.result["metadata"]
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])
        expected = {
            "src/typeb/transport/area_seven_descent_set_nonbinary.py": MAIN_SHA256,
            "测试/只读面积七非二元碰撞验证.py": INDEPENDENT_SHA256,
            "见证/运输/area-seven-descent-set-nonbinary.json": EXPECTED_SHA256,
            "src/typeb/transport/area_seven_loss_family_completeness.py": ROUND218_MAIN_SHA256,
            "测试/只读面积七损失族完备性验证.py": ROUND218_INDEPENDENT_SHA256,
            "见证/运输/area-seven-loss-family-completeness.json": ROUND218_SHA256,
        }
        for relative, digest in expected.items():
            with self.subTest(path=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
