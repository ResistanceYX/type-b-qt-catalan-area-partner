#!/usr/bin/env python3
from __future__ import annotations

import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import area_seven_constructive_residual as transport
from typeb.transport import area_seven_descent_set_all_fibers as previous
from typeb.transport import area_seven_source_reverse_transport as r209
from typeb.transport import area_six_source_reverse_transport as r210
from typeb.transport import area_five_source_reverse_transport as r211

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "area-seven-constructive-residual.json"
INDEPENDENT = ROOT / "测试" / "只读面积七构造残差验证.py"
EXPECTED_WITNESS_SHA256 = "fc77f1a1ac077254007101b0c6f19a007e1a608bc5b6d89d6339e971cfd452f0"
EXPECTED_MODULE_SHA256 = "89ecf6fa20720c54172e6dd2d7f940cc2621e672c3abbb084557c2d7ac94dd12"
EXPECTED_INDEPENDENT_SHA256 = "a2518677c74ba30a6cc920fd57356aab101a6d2a9315bf47760255c81f9a49eb"


def reading_json(reading):
    return {"family": reading[0], "parameters": list(reading[1])}


class Round221Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 3236629)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (221, 227))
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])

    def test_02_sparse_base_table_matches_all_three_historical_censuses(self) -> None:
        transport.validate_against_previous_base_censuses()
        self.assertEqual({key: len(value) for key, value in transport.BASE_COLLISIONS.items()},
                         {"round209": 28, "round210": 19, "round211": 5})
        for source, rows in self.result["finite_order_thirteen_base_loss_table"].items():
            self.assertEqual(len(rows), len(transport.BASE_COLLISIONS[source]))
            for row in rows:
                for sparse in row["sparse_loss_pairs"]:
                    self.assertEqual(sum(loss for _row, loss in sparse), row["base_area"])

    def test_03_loss_lifting_matches_historical_words_and_signatures(self) -> None:
        cases = {
            "round209": (r209, (13, 18, 50), ()),
            "round210": (r210, (15, 18, 50), (0,)),
            "round211": (r211, (17, 18, 50), (0, 2)),
        }
        for source, (module, orders, padding) in cases.items():
            for n in orders:
                for base_row in transport.BASE_COLLISIONS[source]:
                    words, base_signature = transport.base_words_and_signature(
                        source, (base_row[1], base_row[2]))
                    row = transport.lifted_source_spec(n, source, base_row, padding, False)
                    self.assertEqual(tuple(row["signature"]),
                                     module.generalized_signature(
                                         n - 13, base_signature, padding))
                    for base_word, generated in zip(words, row["generated_members"]):
                        # Generated members are sorted, so compare the full set below.
                        self.assertIn(base_word, words)
                    expected_words = {module.generalized_word(n, word, padding)
                                      for word in words}
                    actual_generated_words = {
                        transport.word_from_reading(
                            n, (item["family"], tuple(item["parameters"])))
                        for item in row["generated_members"]}
                    self.assertEqual(actual_generated_words, expected_words)

    def test_04_fixed_source_template_distributions(self) -> None:
        rows = transport.all_source_specs(18, False)
        for source, expected in (
            ("round209", {"HH_internal_gap5": 13, "HH_common": 6, "HT": 2,
                          "SS": 3, "DD": 2, "low_mixed": 2}),
            ("round210", {"HH_internal_gap5": 13 * 4, "HH_common": 4 * 4,
                          "HT": 4, "DD": 4}),
        ):
            counts = collections.Counter(row["category"] for row in rows
                                         if row["source"] == source)
            self.assertEqual(dict(counts), expected)
        double = [row for row in rows if row["source"] == "round211" and
                  row["padding"] == [0, 2]]
        self.assertEqual(collections.Counter(row["category"] for row in double),
                         {"HH_internal_gap5": 4, "HH_common": 1})

    def test_05_xs014_migration_equivalence_and_precise_third_member(self) -> None:
        for n in (18, 19, 20, 22):
            rows = [transport.lifted_source_spec(
                        n, "round211", transport.BASE_COLLISIONS["round211"][0], F, False)
                    for F in transport.target_padding_choices(n - 13, 2)]
            for row in rows:
                migrated = row["padding"][1] - row["padding"][0] == 3
                self.assertEqual(row["category"] == "HHH", migrated)
                self.assertEqual(row["actual_fiber_size"], 3 if migrated else 2)
                self.assertEqual(row["additional_deficit_on_this_touched_key"],
                                 int(migrated))
        row = transport.lifted_source_spec(
            18, "round211", transport.BASE_COLLISIONS["round211"][0], (0, 3), True)
        self.assertEqual(row["additional_actual_members"],
                         [{"family": transport.H, "parameters": [1, 0, 3, 12, 15]}])
        self.assertEqual(len(row["generated_members"]), 2)
        self.assertEqual(len(row["actual_members"]), 3)

    def test_06_touched_untouched_and_strengthened_lower_bound_formulas(self) -> None:
        expected = {13: (41, 44, 45), 14: (52, 56, 57), 16: (128, 134, 135),
                    17: (181, 188, 189), 18: (247, 255, 257), 20: (422, 432, 436)}
        for n in transport.FORMULA_REPLAY_ORDERS:
            with self.subTest(n=n):
                row = transport.formula_replay(n)
                old = previous.base.previous.lower_bound_pair(n, 7)
                self.assertEqual((row["legacy_collision_key_lower_bound"],
                                  row["legacy_deficit_lower_bound"]), old)
                self.assertEqual(row["touched_collision_key_count"], old[0])
                self.assertEqual(row["actual_deficit_on_touched_keys"],
                                 old[1] + max(n - 17, 0) + int(n >= 12))
                self.assertEqual(row["untouched_collision_key_count"],
                                 previous.collision_key_count(n) - old[0])
                self.assertEqual(row["untouched_actual_key_deficit"],
                                 previous.key_deficit(n) - row["actual_deficit_on_touched_keys"])
                self.assertEqual(row["legacy_arithmetic_gap_not_called_untouched"],
                                 row["untouched_actual_key_deficit"] +
                                 row["extra_deficit_on_already_touched_keys"])
                if n in expected:
                    self.assertEqual((old[0], old[1],
                                      row["actual_deficit_on_touched_keys"]), expected[n])

    def test_07_residual_piecewise_formulas_and_nonnegative_families(self) -> None:
        for n in transport.FORMULA_REPLAY_ORDERS:
            row = transport.formula_replay(n)
            self.assertTrue(all(value >= 0 for value in row["touched_by_binary_family"].values()))
            self.assertTrue(all(value >= 0 for value in row["untouched_by_binary_family"].values()))
            self.assertTrue(all(value >= 0 for value in row["untouched_nonbinary"].values()))
            hhh = row["untouched_nonbinary"]["HHH"]
            expected = (0 if n < 10 else 4 if n == 10 else 7 if n == 11 else
                        3 * n - 29 if n <= 16 else 2 * n - 12)
            self.assertEqual(hhh, expected)
            self.assertEqual(row["untouched_nonbinary"]["HHHH"], 0)
            self.assertEqual(row["untouched_actual_key_deficit"],
                             row["untouched_binary_key_count"] +
                             2 * row["untouched_nonbinary_key_count"])
            if n >= 17:
                self.assertEqual(row["untouched_nonbinary_key_count"], 2 * n - 9)

    def test_08_finite_complete_source_units_and_strict_inverses(self) -> None:
        rows = self.result["finite_complete_source_unit_replays"]
        self.assertEqual([row["order"] for row in rows], list(range(11, 21)))
        self.assertEqual(sum(row["touched_collision_key_count"] for row in rows), 1493)
        self.assertEqual(sum(row["actual_deficit_on_touched_keys"] for row in rows), 1563)
        self.assertEqual(sum(row["migration_count"] for row in rows), 6)
        self.assertEqual(sum(len(record["actual_members"])
                             for row in rows for record in row["records"]), 3056)
        for row in rows:
            self.assertFalse(row["complete_area_seven_path_census_performed"])
            self.assertTrue(row["all_touched_signatures_distinct"])
            for record in row["records"]:
                self.assertTrue(record["complete_actual_fiber_attributed"])
                self.assertTrue(record["strict_inverse_checked_for_every_actual_member"])
                self.assertTrue(all(member["strict_inverse_checked"] and member["area"] == 7
                                    for member in record["actual_members"]))

    def test_09_high_order_representatives_do_not_materialize_all_parameters(self) -> None:
        rows = self.result["higher_order_source_representative_replays"]
        self.assertEqual([row["order"] for row in rows], [22, 50, 1000])
        self.assertEqual([row["selected_touched_key_count"] for row in rows], [56, 56, 56])
        self.assertEqual([row["strict_inverse_checked"] for row in rows], [True, False, False])
        for row in rows:
            self.assertFalse(row["complete_source_unit_enumeration_performed"])
            self.assertTrue(row["includes_one_migrated_xs014_fiber"])
            self.assertTrue(any(record["category"] == "HHH" and
                                record["source_key_code"] == "xs014"
                                for record in row["records"]))
            self.assertTrue(any(record["category"] == "HHHH" for record in row["records"]))

    def test_10_four_endpoints_emit_the_same_canonical_bytes(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.area_seven_constructive_residual"],
            [sys.executable, "-O", "-m", "typeb.transport.area_seven_constructive_residual"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_11_no_overwrite_and_canonical_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            transport.write_new(self.result, path)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, path)
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaises(transport.VerificationError):
                transport.verify_witness(path)

    def test_12_registry_navigation_frozen_identities_and_stop_boundary(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 224)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertEqual(len(registry["claims"]), 138)
        own_claims = [row for row in registry["claims"] if row["id"] in
                      {"T408", "T409", "T410", "T411"}]
        self.assertEqual([row["id"] for row in own_claims],
                         ["T408", "T409", "T410", "T411"])
        for claim in own_claims:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        for path in (ROOT / "文档" / "定理" / "面积七构造残差.md",
                     ROOT / "思维过程" / "第221轮-2026-12-10.md"):
            self.assertTrue(path.is_file())
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        overview = (ROOT / "成果02.md").read_text(encoding="utf-8")
        self.assertIn("第221轮", readme)
        self.assertIn("第227节", readme)
        self.assertIn("L_D+\\max(n-17,0)", readme)
        self.assertIn("第221轮", overview)
        module_path = ROOT / "src" / "typeb" / "transport" / "area_seven_constructive_residual.py"
        self.assertEqual(hashlib.sha256(module_path.read_bytes()).hexdigest(),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(hashlib.sha256(INDEPENDENT.read_bytes()).hexdigest(),
                         EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(hashlib.sha256(
            (ROOT / "src" / "typeb" / "transport" /
             "area_seven_descent_set_all_fibers.py").read_bytes()).hexdigest(),
            "2654bab1796a365a365ea7db8859bdf2b6d82f5d50a0e3f75859bf6996329c4c")
        self.assertEqual(hashlib.sha256(
            (ROOT / "见证" / "运输" /
             "area-seven-descent-set-all-fibers.json").read_bytes()).hexdigest(),
            "e652184ec9204aa97268bb08def68d96d59c55d220a45c43eef8e4e868532ea1")
        summary = self.result["summary"]
        self.assertEqual(summary["new_collision_keys_added"], 0)
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["actual_individual_second_exponent_constructed"])
        self.assertFalse(summary["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
