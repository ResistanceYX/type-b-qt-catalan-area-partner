#!/usr/bin/env python3
"""Round 218 focused acceptance for area-seven loss-family completeness."""
from __future__ import annotations

import ast
import collections
import hashlib
import json
import math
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

from typeb.transport import area_seven_loss_family_completeness as transport
from typeb.transport import area_three_quadruple_padding_saturation as previous

WITNESS = ROOT / "见证/运输/area-seven-loss-family-completeness.json"
INDEPENDENT = ROOT / "测试/只读面积七损失族完备性验证.py"
EXPECTED_SIZE = 108960
EXPECTED_SHA256 = "25cb5dbb8384b844856842341327c05c9be7d5fd585de8a76750e07db902a908"
MAIN_SHA256 = "06f4b86db296b6ebee21474abbb883ddae7cd46979b9c29485c7dfbca3bd8e02"
INDEPENDENT_SHA256 = "fbf23cc4dcc10b5d060e7653752d1a15e717d4ac632afca88893583bb01e2ef5"
ROUND217_SHA256 = "4884933170e0eecb585bf1e6c6c7f350e65d746566d1aefdda33ecee870dfcdd"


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


def independent_formula(n: int) -> int:
    if n <= 2:
        return 0
    C = lambda a, b: math.comb(a, b) if 0 <= b <= a else 0
    return (C(n, 7) + (n - 1) * C(n - 2, 4) +
            (n - 2) * (n - 3) * (n - 4) + n * (n - 3) +
            C(n - 2, 3) + n - 3 + 1)


class Round218AreaSevenLossFamilyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        transport.validate_against_round217()
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (218, 224))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round217_witness_sha256"], ROUND217_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积七损失族完备性验证.py", optimized=optimized)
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
        for text in ("def path_from_partition", "def area_seven_loss_partitions",
                     "def reading_from_losses", "def word_from_reading",
                     "def complete_census", "def replace_en_with_nn_at",
                     "sys.stdout.buffer.write"):
            self.assertIn(text, source)

    def test_03_arbitrary_order_path_formula_and_safe_low_order_conventions(self) -> None:
        self.assertEqual([transport.area_seven_path_count(n) for n in range(1, 23)],
                         [transport.EXPECTED_PATH_COUNTS[n] for n in range(1, 23)])
        for n in list(range(1, 31)) + [50, 100, 1000]:
            with self.subTest(n=n):
                self.assertEqual(transport.area_seven_path_count(n), independent_formula(n))
                self.assertEqual(sum(transport.family_counts(n).values()), independent_formula(n))
        self.assertEqual([transport.area_seven_path_count(n) for n in range(1, 10)],
                         [0, 0, 1, 6, 20, 55, 134, 299, 622])
        self.assertEqual(transport.area_seven_path_count(1000), independent_formula(1000))

    def test_04_every_loss_partition_has_one_canonical_reading_through_order_twelve(self) -> None:
        for n in range(1, 13):
            count = 0
            seen = set()
            for partition in transport.area_seven_loss_partitions(n):
                losses = tuple(transport.staircase(n)[row] -
                               (partition[row] if row < len(partition) else 0)
                               for row in range(n))
                reading = transport.reading_from_losses(n, losses)
                self.assertEqual(transport.loss_vector(n, transport.losses_from_reading(n, reading)),
                                 losses)
                record = transport.record_from_reading(n, reading, True)
                self.assertEqual(tuple(record["strict_partition"]), partition)
                self.assertNotIn(partition, seen)
                seen.add(partition)
                count += 1
            self.assertEqual(count, transport.EXPECTED_PATH_COUNTS[n])

    def test_05_all_ten_geometric_families_and_their_parameter_counts(self) -> None:
        self.assertEqual(len(transport.FAMILIES), len(set(transport.FAMILIES)))
        self.assertEqual(len(transport.FAMILIES), 10)
        self.assertEqual(set(transport.FAMILY_LOSS_TYPES.values()), set(transport.LOSS_TYPES))
        self.assertEqual(transport.family_counts(21), {
            "seven_corners": 116280,
            "two_one_four_singles": 77520,
            "separated_two_one_blocks_with_single": 2907,
            "two_two_one_two_singles": 2907,
            "two_two_two_one": 18,
            "three_two_one_with_single": 342,
            "terminal_two_three_with_single": 18,
            "terminal_two_one_three": 18,
            "terminal_three_three_singles": 969,
            "terminal_three_three": 1,
        })
        for n in (3, 4, 5, 6, 7, 13, 21, 50):
            for family in transport.FAMILIES:
                reading = transport.representative_reading(n, family)
                if transport.family_count(n, family) == 0:
                    self.assertIsNone(reading)
                    continue
                self.assertIsNotNone(reading)
                record = transport.record_from_reading(n, reading, n <= 21)
                self.assertEqual(record["area"], 7)
                self.assertEqual(record["loss_type"], transport.FAMILY_LOSS_TYPES[family])
        for bad in (("seven_corners", (0, 1, 2, 3, 4, 5)),
                    ("two_one_four_singles", (0, 1, 2, 3, 4)),
                    ("two_two_two_one", (-1,)),
                    ("terminal_three_three", (0,))):
            with self.subTest(bad=bad), self.assertRaises(Exception):
                transport.record_from_reading(10, bad, False)

    def test_06_complete_path_censuses_and_round217_compatibility(self) -> None:
        rows = self.result["complete_area_seven_path_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 23)))
        self.assertEqual(sum(row["complete_area_seven_actual_path_count"] for row in rows), 908524)
        old = json.loads((ROOT / "见证/运输/area-three-quadruple-padding-saturation.json").read_bytes())
        old_by_order = {row["order"]: row for row in old["complete_area_seven_strict_partition_censuses"]}
        for row in rows:
            n = row["order"]
            self.assertEqual(row["complete_area_seven_actual_path_count"],
                             transport.EXPECTED_PATH_COUNTS[n])
            self.assertEqual(sum(row["loss_family_path_counts"].values()),
                             transport.EXPECTED_PATH_COUNTS[n])
            self.assertEqual(sum(row["geometric_family_path_counts"].values()),
                             transport.EXPECTED_PATH_COUNTS[n])
            self.assertTrue(row["all_loss_vectors_have_exactly_one_canonical_reading"])
            self.assertFalse(row["full_ballot_path_set_enumerated"])
            if n in (21, 22):
                self.assertEqual(row["loss_family_path_counts"],
                                 old_by_order[n]["loss_family_path_counts"])
        self.assertEqual(rows[20]["loss_family_path_counts"]["2^2^1^1^1"], 5814)
        self.assertEqual(rows[21]["loss_family_path_counts"]["2^2^1^1^1"], 6840)

    def test_07_finite_full_signature_censuses_and_collision_examples(self) -> None:
        rows = [row for row in self.result["complete_area_seven_path_censuses"]
                if row["full_signature_census_performed"]]
        self.assertEqual([row["order"] for row in rows], list(range(1, 17)))
        self.assertEqual(sum(row["complete_area_seven_actual_path_count"] for row in rows), 75102)
        self.assertEqual([row["complete_area_seven_key_count_in_this_finite_census"] for row in rows],
                         [0, 0, 1, 6, 20, 53, 121, 265, 553, 1101, 2083, 3767,
                          6548, 10983, 17845, 28182])
        self.assertEqual([row["finite_collision_key_count"] for row in rows],
                         [0, 0, 0, 0, 0, 2, 12, 33, 66, 112, 181, 280,
                          407, 569, 770, 1014])
        self.assertEqual([row["finite_key_deficit"] for row in rows],
                         [0, 0, 0, 0, 0, 2, 13, 34, 69, 119, 192, 293,
                          424, 590, 795, 1043])
        self.assertEqual([row["finite_maximum_fiber_size"] for row in rows],
                         [0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4])
        self.assertEqual(sum(row["finite_collision_key_count"] for row in rows), 3446)
        for row in rows:
            n = row["order"]
            for example in row["first_five_collision_examples_by_signature"]:
                self.assertGreaterEqual(example["fiber_size"], 2)
                self.assertEqual(len(example["words"]), len(set(example["words"])))
                for reading in example["readings"]:
                    record = transport.record_from_reading(
                        n, (reading["family"], tuple(reading["parameters"])), True)
                    self.assertIn(record["word"], example["words"])
                    self.assertEqual(record["descent_positions"], example["descent_positions"])
            self.assertFalse(row["arbitrary_order_collision_classification_claimed"])
        seven = rows[6]
        self.assertEqual(seven["finite_fiber_size_histogram"], {"1": 109, "2": 11, "3": 1})
        twelve = rows[11]
        self.assertEqual(twelve["finite_fiber_size_histogram"],
                         {"1": 3487, "2": 268, "3": 11, "4": 1})
        four_key = "two_one_four_singles+" * 4
        self.assertIn(four_key[:-1], twelve["finite_collision_family_histogram"])

    def test_08_formula_replays_and_strict_inverse_representatives(self) -> None:
        formulas = self.result["closed_form_formula_replays"]
        self.assertEqual(len(formulas), 28)
        self.assertEqual([row["order"] for row in formulas[-3:]], [50, 100, 1000])
        for row in formulas:
            self.assertEqual(row["area_seven_path_count"], independent_formula(row["order"]))
            self.assertFalse(row["strict_partition_inverse_replayed"])
        replays = self.result["one_representative_per_family_strict_inverse_replays"]
        self.assertEqual([row["order"] for row in replays], list(range(3, 17)) + [50])
        self.assertEqual([row["family_count"] for row in replays[:5]], [1, 5, 8, 9, 10])
        for row in replays:
            self.assertEqual(len(row["records"]), row["family_count"])
            self.assertFalse(row["full_area_seven_fiber_enumerated"])
            for record in row["records"]:
                self.assertTrue(record["strict_inverse_checked"])
                reading = (record["family"], tuple(record["parameters"]))
                self.assertEqual(transport.record_from_reading(row["order"], reading, True), record)

    def test_09_theorem_scope_and_round217_lower_bound_unchanged(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("q is 0,1,2", theorem["omitted_tail"])
        self.assertIn("at least ten", theorem["loss_at_most_three"])
        self.assertIn("zero tail of length two", theorem["three_one_four_terminal"])
        self.assertIn("not a complete arbitrary-order full-descent", theorem["scope_boundary"])
        summary = self.result["summary"]
        self.assertTrue(summary["arbitrary_order_path_classification_proved"])
        self.assertTrue(summary["arbitrary_order_path_count_proved"])
        self.assertFalse(summary["arbitrary_order_collision_classification_claimed"])
        self.assertFalse(summary["arbitrary_order_key_count_claimed"])
        self.assertFalse(summary["round217_lower_bound_changed"])
        for n, area in ((13, 5), (13, 7), (17, 7), (21, 7)):
            pair = previous.lower_bound_pair(n, area)
            self.assertEqual(pair, transport.previous.lower_bound_pair(n, area))
        self.assertEqual(previous.lower_bound_pair(13, 5), (12, 12))

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_seven_loss_family_completeness", "--verify")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stderr, b"")
        report = json.loads(done.stdout)
        self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                         (EXPECTED_SIZE, EXPECTED_SHA256, True))
        with mock.patch.object(transport, "build_analysis", return_value=self.result):
            with self.assertRaises(Exception):
                transport.main(["--write-new"])
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)
        with tempfile.TemporaryDirectory(prefix="round218-test-") as temporary:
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
            tampered["summary"]["arbitrary_order_collision_classification_claimed"] = True
            broken = root / "broken.json"
            broken.write_bytes(transport.canonical_bytes(tampered))
            with mock.patch.object(transport, "build_analysis", return_value=self.result):
                with self.assertRaises(Exception):
                    transport.verify_witness(broken)
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)

    def test_11_registry_navigation_log_and_reproduction(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 219)
        self.assertEqual(len(registry["claims"]), 116)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(395, 399):
            claim = claims[f"T{number}"]
            self.assertIn("第224", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T402")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第218轮", "面积7", "416", "十族", "路径计数"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积七损失族完备性.md",
                         "思维过程/第218轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("218", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积七损失族完备性.md",
                         "思维过程/第218轮-2026-12-09.md"):
            self.assertIn("area-seven-loss-family-completeness.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积七损失族完备性.md").read_text(encoding="utf-8")
        for text in ("908524", "75102", "3446", "四元", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T395", index)
        self.assertIn("T398", index)
        log = (ROOT / "思维过程/第218轮-2026-12-09.md").read_text(encoding="utf-8")
        for text in ("max() iterable argument is empty", "零尾部", "损失向量", "不得外推"):
            self.assertIn(text, log)

    def test_12_stop_boundary_and_frozen_file_identities(self) -> None:
        summary = self.result["summary"]
        for field in ("natural_area_partner_constructed",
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
            "src/typeb/transport/area_seven_loss_family_completeness.py": MAIN_SHA256,
            "测试/只读面积七损失族完备性验证.py": INDEPENDENT_SHA256,
            "见证/运输/area-seven-loss-family-completeness.json": EXPECTED_SHA256,
            "src/typeb/transport/area_three_quadruple_padding_saturation.py":
                "e1a52c8b2d44f7f165f3ff5e7704251dbd447ed2335a3f5f4d38b7ed4607e50e",
            "测试/只读面积三源纤维四填充饱和验证.py":
                "706b5950d733dbe10c22fcc48b019b9d449e9ecf8aa4c1f9d347cdd36bfcd6f1",
            "见证/运输/area-three-quadruple-padding-saturation.json": ROUND217_SHA256,
        }
        for relative, digest in expected.items():
            with self.subTest(path=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
