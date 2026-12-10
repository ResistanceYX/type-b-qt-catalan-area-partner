#!/usr/bin/env python3
"""Round 220 focused acceptance for every area-seven full-signature fiber."""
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

from typeb.transport import area_seven_descent_set_all_fibers as transport
from typeb.transport import area_seven_descent_set_nonbinary as previous
from typeb.transport import area_three_quadruple_padding_saturation as lower_bound

WITNESS = ROOT / "见证/运输/area-seven-descent-set-all-fibers.json"
INDEPENDENT = ROOT / "测试/只读面积七全部碰撞验证.py"
EXPECTED_SIZE = 2100107
EXPECTED_SHA256 = "e652184ec9204aa97268bb08def68d96d59c55d220a45c43eef8e4e868532ea1"
MAIN_SHA256 = "2654bab1796a365a365ea7db8859bdf2b6d82f5d50a0e3f75859bf6996329c4c"
INDEPENDENT_SHA256 = "358260a5b3eaed7cb88c38a9a4cbd1a2a4010e9c91ea52843170bcdf7bc30de6"
ROUND219_SHA256 = "bb7ae82450577d5405c98f05a787155cb43981a9a5505bca8a89bc597f3648ce"
ROUND219_MAIN_SHA256 = "0c0cfe2b044b5dfaa3e90945bd092824de9a92d6119d4e11b9c821ea2f6c585f"
ROUND219_INDEPENDENT_SHA256 = "03db842a411db447340eb91a838edfb70755b57bef95a08577076dae83f5329b"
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


class Round220AreaSevenAllFiberTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        transport.validate_against_round219()
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (220, 226))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round219_module_sha256"], ROUND219_MAIN_SHA256)

    def test_02_main_optimized_and_independent_normal_optimized_byte_replays(self) -> None:
        done = run_python("-m", "typeb.transport.area_seven_descent_set_all_fibers",
                          optimized=True)
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stdout, self.raw)
        self.assertEqual(done.stderr, b"")
        for optimized in (False, True):
            with self.subTest(independent_optimized=optimized):
                done = run_python("测试/只读面积七全部碰撞验证.py", optimized=optimized)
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
        self.assertLessEqual(imported, {"__future__", "collections", "functools", "itertools",
                                        "json", "math", "sys"})
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        for forbidden in ("open(", "Path(", "read_bytes(", "read_text(",
                          "write_bytes(", "write_text("):
            self.assertNotIn(forbidden, source)
        for text in ("# ROUND218_SHARED_BODY_START", "# ROUND219_SHARED_BODY_START",
                     "# ROUND220_SHARED_BODY_START", "def _hh_specs", "def _ss_specs",
                     "def _dd_specs", "def _ht_specs", "def total_key_count",
                     "def complete_census", "sys.stdout.buffer.write"):
            self.assertIn(text, source)

    def test_03_hh_templates_marked_pair_count_and_hht_hhhh_exclusions(self) -> None:
        self.assertEqual([transport.hh_noncommon_count(n) for n in range(8, 13)],
                         [4, 16, 40, 80, 140])
        self.assertEqual([transport.hh_common_binary_count(n) for n in range(8, 13)],
                         [6, 17, 23, 35, 59])
        self.assertEqual([transport.hh_binary_count(n) for n in range(8, 17)],
                         [10, 33, 63, 115, 199, 307, 449, 629, 851])
        for n in (8, 9, 10, 11, 12, 16, 22, 25):
            specs = transport.expected_binary_specs(n)
            hh = [row for row in specs if row["kind"].startswith("HH_")]
            self.assertEqual(len(hh), transport.hh_binary_count(n))
            self.assertEqual(len({row["signature"] for row in hh}), len(hh))
        for n in (9, 12):
            ordinary = transport._hht_ordinary(n)
            self.assertIsNotNone(ordinary)
            label = f"HH_common_O_{'_'.join(map(str, ordinary))}"
            self.assertNotIn(label, {row["kind"] for row in transport.expected_binary_specs(n)})
        hht = [row for row in previous.expected_nonbinary_specs(9)
               if row["kind"].startswith("HHT_")]
        self.assertEqual(len(hht), 1)
        self.assertEqual(len(hht[0]["members"]), 3)
        self.assertEqual(transport.hh_marked_candidate_pair_count(12), 90)
        self.assertEqual(transport.hh_common_binary_count(12), 90 - 3 * 8 - 6 - 1)

    def test_04_ss_five_mechanisms_and_sss_subpair_deletions(self) -> None:
        self.assertEqual([transport.ss_binary_count(n) for n in range(1, 13)],
                         [0, 0, 0, 0, 0, 0, 3, 7, 9, 13, 17, 21])
        for n in (7, 8, 9, 10, 16, 22, 25):
            specs = [row for row in transport.expected_binary_specs(n)
                     if row["kind"].startswith("SS_")]
            mechanism_counts = {letter: sum(row["kind"].startswith(f"SS_{letter}_") or
                                            (letter == "E" and row["kind"] == "SS_E_terminal_common_class")
                                            for row in specs)
                                for letter in "ABCDE"}
            self.assertEqual(sum(mechanism_counts.values()), transport.ss_binary_count(n))
            self.assertEqual(mechanism_counts["A"], n - 6)
            self.assertEqual(mechanism_counts["D"], n - 6)
            self.assertEqual(mechanism_counts["E"], 1)
            self.assertEqual(mechanism_counts["B"],
                             n - 6 - int(n >= 7) - int(n >= 9))
            self.assertEqual(mechanism_counts["C"], mechanism_counts["B"])
        for n, kind in ((7, "S1_two"), (9, "S2_two")):
            triples = [row for row in previous.expected_nonbinary_specs(n)
                       if row["kind"].startswith(kind)]
            self.assertEqual(len(triples), 1)
            binary_signatures = {row["signature"] for row in transport.expected_binary_specs(n)}
            self.assertNotIn(triples[0]["signature"], binary_signatures)

    def test_05_dd_ht_low_mixed_and_all_binary_formulas(self) -> None:
        self.assertEqual([transport.dd_binary_count(n) for n in range(6, 13)],
                         [0, 0, 3, 5, 7, 9, 11])
        self.assertEqual([transport.ht_binary_count(n) for n in range(6, 13)],
                         [0, 3, 7, 10, 16, 23, 31])
        self.assertEqual([transport.low_mixed_binary_count(n) for n in range(5, 11)],
                         [0, 2, 5, 5, 6, 6])
        self.assertEqual([transport.binary_key_count(n) for n in range(1, 17)],
                         list(transport.EXPECTED_BINARY_COUNTS))
        for n in transport.ROUND220_FORMULA_REPLAY_ORDERS:
            with self.subTest(n=n):
                row = transport.formula_replay(n)
                self.assertEqual(row["arithmetic_binary_key_count"], transport.binary_key_count(n))
                self.assertEqual(row["arithmetic_collision_key_count"], transport.collision_key_count(n))
                self.assertEqual(row["arithmetic_total_key_count"], transport.total_key_count(n))
                self.assertEqual(row["arithmetic_key_deficit"],
                                 transport.area_seven_path_count(n) - transport.total_key_count(n))
                self.assertEqual(row["binary_templates_entity_materialized"], n <= 25)
                self.assertTrue(row["total_key_count_computed"])
        for n in (8, 9, 12, 16):
            kinds = {row["kind"].split("_O_", 1)[0] for row in transport.expected_binary_specs(n)}
            self.assertTrue(any(kind.startswith("DD_common") for kind in kinds) if n >= 8 else True)
            self.assertTrue(any(kind.startswith("HT_A") for kind in kinds))

    def test_06_complete_finite_censuses_match_every_collision_template(self) -> None:
        rows = self.result["complete_finite_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 17)))
        self.assertEqual(sum(row["complete_area_seven_actual_path_count"] for row in rows), 75102)
        self.assertEqual([row["finite_binary_key_count"] for row in rows],
                         list(transport.EXPECTED_BINARY_COUNTS))
        self.assertEqual([row["finite_collision_key_count"] for row in rows],
                         list(transport.EXPECTED_COLLISION_COUNTS))
        self.assertEqual([row["complete_area_seven_key_count_in_this_finite_census"] for row in rows],
                         list(transport.EXPECTED_KEY_COUNTS))
        self.assertEqual(sum(row["finite_binary_key_count"] for row in rows), 3323)
        self.assertEqual(sum(row["finite_nonbinary_key_count"] for row in rows), 123)
        self.assertEqual(sum(row["finite_collision_key_count"] for row in rows), 3446)
        self.assertEqual(sum(row["finite_key_deficit"] for row in rows), 3574)
        for row in rows:
            self.assertTrue(row["every_collision_signature_decoded_exactly_in_this_finite_census"])
            self.assertTrue(row["every_collision_fiber_matched_to_exactly_one_template"])
            self.assertTrue(row["finite_evidence_not_the_arbitrary_order_proof"])
            self.assertTrue(row["all_binary_fibers_classified_at_arbitrary_order"])
            self.assertEqual(len(row["binary_fibers"]), row["finite_binary_key_count"])
            for fiber in row["binary_fibers"] + row["nonbinary_fibers"]:
                self.assertGreaterEqual(fiber["fiber_size"], 2)
                self.assertEqual(len(fiber["words"]), len(set(fiber["words"])))
                self.assertTrue(fiber["strict_inverse_checked_for_every_member"])
        for n in (6, 7, 8, 9, 12, 16):
            actual = transport.complete_census(n)
            self.assertEqual(actual["finite_key_deficit"], transport.key_deficit(n))

    def test_07_formula_and_higher_order_representative_replays(self) -> None:
        formulas = self.result["closed_form_all_key_replays"]
        self.assertEqual(len(formulas), 28)
        self.assertEqual([row["order"] for row in formulas],
                         list(transport.ROUND220_FORMULA_REPLAY_ORDERS))
        replays = self.result["higher_order_binary_representative_replays"]
        self.assertEqual([row["order"] for row in replays],
                         list(transport.ROUND220_REPRESENTATIVE_ORDERS))
        self.assertEqual(sum(row["selected_binary_fiber_count"] for row in replays), 240)
        expected_mechanisms = {"HH": 4, "SS": 9, "DD": 5, "HT": 6, "low_mixed": 6}
        for row in replays:
            self.assertEqual(row["selected_binary_fiber_count"], 30)
            self.assertEqual(row["selected_mechanism_counts"], expected_mechanisms)
            self.assertEqual(row["strict_inverse_checked"], row["order"] <= 22)
            self.assertEqual(row["full_decoder_checked_for_every_selected_fiber"], row["order"] <= 22)
            self.assertFalse(row["complete_area_seven_fiber_enumerated"])
            self.assertFalse(row["all_binary_fibers_entity_materialized"])
            for fiber in row["selected_binary_fibers"]:
                self.assertEqual(fiber["fiber_size"], 2)
                self.assertEqual(fiber["strict_inverse_checked_for_every_member"], row["order"] <= 22)
        self.assertEqual(transport.representative_replay(50)["selected_binary_fiber_count"], 30)

    def test_08_arbitrary_order_theorem_scope_and_previous_lower_bound(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("S1 subpair", theorem["SS_different_first_token_proof"])
        self.assertIn("S2 subpair", theorem["SS_different_first_token_proof"])
        self.assertIn("n-3 when", theorem["DD_token_classification_and_count"])
        self.assertIn("6binom(n-6,2)", theorem["HH_count_proof"])
        self.assertIn("area seven only", theorem["scope_boundary"])
        self.assertTrue(theorem["all_binary_fibers_classified"])
        self.assertTrue(theorem["all_collision_fibers_classified"])
        self.assertTrue(theorem["total_key_count_formula_claimed"])
        self.assertFalse(theorem["round217_lower_bound_changed"])
        self.assertFalse(theorem["original_problem_solved"])
        for n, area in ((13, 5), (13, 7), (17, 7), (21, 7)):
            self.assertEqual(lower_bound.lower_bound_pair(n, area),
                             previous.base.previous.lower_bound_pair(n, area))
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
        with tempfile.TemporaryDirectory(prefix="round220-test-") as temporary:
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
            tampered["summary"]["arbitrary_order_all_binary_collisions_classified"] = False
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
        for number in range(403, 408):
            claim = claims[f"T{number}"]
            self.assertIn("第226", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        self.assertEqual(registry["claims"][-1]["id"], "T407")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第220轮", "面积7", "421", "全部二元", "K_7"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积七全部碰撞.md",
                         "思维过程/第220轮-2026-12-10.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("220", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积七全部碰撞.md",
                         "思维过程/第220轮-2026-12-10.md"):
            self.assertIn("area-seven-descent-set-all-fibers.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积七全部碰撞.md").read_text(encoding="utf-8")
        for text in ("75102", "3446", "3323", "3574", "SS-E", "HHT", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T403", index)
        self.assertIn("T407", index)
        log = (ROOT / "思维过程/第220轮-2026-12-10.md").read_text(encoding="utf-8")
        for text in ("HHT", "S1", "S2", "n-3", "不得外推", "四端"):
            self.assertIn(text, log)

    def test_11_stop_boundary_and_frozen_file_identities(self) -> None:
        summary = self.result["summary"]
        for field in ("arbitrary_order_all_binary_collisions_classified",
                      "arbitrary_order_all_collision_fibers_classified",
                      "arbitrary_order_total_key_count_formula_claimed"):
            self.assertTrue(summary[field], field)
        for field in ("round217_lower_bound_changed", "natural_area_partner_constructed",
                      "actual_individual_second_exponent_constructed",
                      "arbitrary_order_actual_saved_target_constructed",
                      "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[field], field)
        metadata = self.result["metadata"]
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])
        expected = {
            "src/typeb/transport/area_seven_descent_set_all_fibers.py": MAIN_SHA256,
            "测试/只读面积七全部碰撞验证.py": INDEPENDENT_SHA256,
            "见证/运输/area-seven-descent-set-all-fibers.json": EXPECTED_SHA256,
            "src/typeb/transport/area_seven_descent_set_nonbinary.py": ROUND219_MAIN_SHA256,
            "测试/只读面积七非二元碰撞验证.py": ROUND219_INDEPENDENT_SHA256,
            "见证/运输/area-seven-descent-set-nonbinary.json": ROUND219_SHA256,
            "src/typeb/transport/area_seven_loss_family_completeness.py": ROUND218_MAIN_SHA256,
            "测试/只读面积七损失族完备性验证.py": ROUND218_INDEPENDENT_SHA256,
            "见证/运输/area-seven-loss-family-completeness.json": ROUND218_SHA256,
        }
        for relative, digest in expected.items():
            with self.subTest(path=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
