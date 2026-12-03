import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import band_refinement as br
from typeb.transport import folded_dinv_reversal_obstruction as fd
from typeb.transport import typed_dinv_fiber_obstruction as td


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/typed-dinv-fiber-obstruction.json"
VERIFIER = ROOT / "测试/只读分型Dinv面积一验证.py"
THEOREM = ROOT / "文档/定理/分型Dinv与面积一纤维障碍.md"
SHA256 = "d673ec86130fa7a1f1a159fc758d42c1e934b3b8bd6ff55e340deb4c1faa548f"
BYTES = 619598
ROUND98_SHA256 = "eb39d1f890cbeb1b2acf1d478227fe47fb7b6a12fe9bdf815bcfda6e2d73f53c"


class Round99Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(WITNESS.read_text())
        cls.payload = td.build_analysis(7)

    def test_01_witness_hash_and_deterministic_rebuild(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        self.assertEqual(self.saved, self.payload)
        result = td.verify_witness()
        self.assertEqual(result["status"], "ok")
        self.assertEqual(result["sha256"], SHA256)
        self.assertTrue(result["non_area_global_coordinate_constructed"])
        self.assertFalse(result["natural_area_partner_claimed"])

    def test_02_complete_orders_distributions_and_certificate_counts(self):
        summary = self.payload["summary"]
        self.assertEqual(summary["paths_checked"], 4706)
        self.assertEqual(summary["typed_coordinate_checks"], 4706)
        self.assertEqual(summary["original_and_typed_union_closure_checks"], 3 * 4706)
        self.assertEqual(summary["original_and_typed_intersection_closure_checks"], 3 * 4706)
        self.assertEqual(summary["band_type_vanishing_checks"], 56)
        self.assertEqual(summary["area_one_paths_checked"], 464)
        self.assertEqual(summary["area_one_orbit_certificates_checked"], 3 * 464)
        self.assertEqual(summary["symbolic_obstruction_checks"], 99)
        rows = self.payload["order_regression"]
        self.assertEqual([row["paths_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924, 3432])
        for row in rows:
            self.assertEqual(sum(term[7] for term in row["joint_typed_distribution"]),
                             row["paths_checked"])
            self.assertEqual(row["band_type_vanishing_checks"], 2 * row["n"])

    def test_03_typed_pairs_partition_original_pair_set(self):
        for n in range(1, 6):
            for word in research.enumerate_paths(n):
                record = td.typed_folded_coordinates(word)
                vector = tuple(record["area_vector"])
                type0, type1 = td.typed_dinv_pairs(vector)
                self.assertTrue(type0.isdisjoint(type1))
                self.assertEqual(type0 | type1, fd.dinv_pairs(vector))
                self.assertEqual(len(type0), record["type0_raw_pairs"])
                self.assertEqual(len(type1), record["type1_raw_pairs"])
        # The original pair set itself still need not be reversal-stable.
        pairs = fd.dinv_pairs((0, 1, 1, 1))
        with self.assertRaises(fd.VerificationError):
            fd.orbit_data(4, pairs)

    def test_04_principal_band_type_one_vanishes_through_order_thirty(self):
        checks = 0
        for n in range(2, 31):
            for r in range(2 * n):
                vector = fd.expected_band_area_vector(n, r)
                type0, type1 = td.typed_dinv_pairs(vector)
                self.assertEqual(type1, frozenset())
                self.assertEqual(type0, fd.dinv_pairs(vector))
                record = td.typed_folded_coordinates(br.principal_word(n, r))
                self.assertEqual(tuple(record["area_vector"]), vector)
                self.assertEqual((record["type0_union_orbits_U0"],
                                  record["type0_intersection_orbits_I0"]),
                                 fd.band_folded_formulas(n, r))
                self.assertEqual((record["type1_union_orbits_U1"],
                                  record["type1_intersection_orbits_I1"]), (0, 0))
                checks += 1
        self.assertEqual(checks, sum(2 * n for n in range(2, 31)))

    def test_05_area_one_classification_vectors_and_certificates(self):
        certificate_checks = 0
        for n in range(2, 31):
            records = td.area_one_records(n)
            self.assertEqual(len(records), n)
            for k, record in enumerate(records):
                self.assertEqual(record["word"], td.area_one_word(n, k))
                self.assertEqual(tuple(record["area_vector"]),
                                 td.expected_area_one_vector(n, k))
                self.assertEqual(record["area"], 1)
                certificates = td.area_one_orbit_certificate(n, k)
                self.assertEqual(certificates["original"]["union_orbits"],
                                 record["union_orbits_U"])
                self.assertEqual(certificates["type0"]["intersection_orbits"],
                                 record["type0_intersection_orbits_I0"])
                self.assertEqual(certificates["type1"]["union_orbits"],
                                 record["type1_union_orbits_U1"])
                certificate_checks += 3
            if n <= 8:
                actual = {word for word in research.enumerate_paths(n)
                          if research.area(word) == 1}
                self.assertEqual(actual, {record["word"] for record in records})
        self.assertEqual(certificate_checks, 3 * 464)

    def test_06_second_order_complete_records(self):
        actual = {
            row["word"]: (row["area"], row["union_orbits_U"], row["intersection_orbits_I"],
                          row["type0_union_orbits_U0"], row["type0_intersection_orbits_I0"],
                          row["type1_union_orbits_U1"], row["type1_intersection_orbits_I1"])
            for row in self.payload["second_order_complete_records"]
        }
        expected = {
            "NNNN": (4, 0, 0, 0, 0, 0, 0),
            "NNNE": (3, 1, 0, 1, 0, 0, 0),
            "NNEN": (2, 3, 1, 3, 1, 0, 0),
            "NNEE": (1, 2, 2, 1, 1, 1, 1),
            "NENN": (1, 3, 2, 3, 1, 1, 0),
            "NENE": (0, 4, 4, 4, 4, 0, 0),
        }
        self.assertEqual(actual, expected)

    def test_07_arbitrary_order_six_coordinate_obstruction(self):
        for n in range(2, 101):
            obstruction = td.six_coordinate_linear_obstruction(n)
            self.assertEqual(obstruction["unique_aggregate_survivor"], {"A": 1, "B": 0})
            self.assertEqual(obstruction["first_band_area"], n)
            self.assertEqual(obstruction["forced_first_band_value"], n * n - 1)
            self.assertEqual(obstruction["high_band_area"], n * n - 1)
            self.assertEqual(obstruction["forced_high_band_value"], 1)
            self.assertEqual(obstruction["required_transpose_high_value"], n)
            self.assertTrue(obstruction["positive_first_term_cannot_cancel"])
            self.assertTrue(obstruction["type1_coordinates_vanish_on_principal_band"])
            self.assertTrue(obstruction["all_admissible_six_coordinate_linear_statistics_fail"])

    def test_08_round98_subclass_and_new_coordinates_not_renaming(self):
        self.assertTrue(self.payload["summary"]["round98_linear_class_strictly_contained"])
        # Setting alpha0=beta0=alpha1=beta1=0 recovers exactly the old linear class.
        for n in range(2, 9):
            for k in range(n - 1):
                record = td.typed_folded_coordinates(td.area_one_word(n, k))
                self.assertEqual((record["union_orbits_U"], record["intersection_orbits_I"]),
                                 (n * n - 2, (n - 1) ** 2 + 1))
                self.assertEqual((record["type0_union_orbits_U0"],
                                  record["type0_intersection_orbits_I0"],
                                  record["type1_union_orbits_U1"],
                                  record["type1_intersection_orbits_I1"]),
                                 (n * n - 3, (n - 2) ** 2 + 1, 2 * n - 3, 1))
                self.assertNotEqual(record["union_orbits_U"], record["type0_union_orbits_U0"])

    def test_09_nonnegative_integer_terms_cannot_cancel(self):
        symbolic = self.payload["symbolic_six_coordinate_obstruction_n2_through_n100"]
        self.assertEqual(len(symbolic), 99)
        for row in symbolic:
            self.assertEqual(row["statistic_requirement"], "nonnegative integer value on every path")
            self.assertEqual(row["coefficient_domain"], "arbitrary real coefficients")
            self.assertTrue(row["positive_first_term_cannot_cancel"])
            self.assertNotEqual(row["forced_high_band_value"],
                                row["required_transpose_high_value"])

    def test_10_invalid_inputs_are_rejected(self):
        with self.assertRaises(td.VerificationError):
            td.typed_dinv_pairs((0,))
        with self.assertRaises(td.VerificationError):
            td.typed_dinv_pairs((0, -1))
        with self.assertRaises(td.VerificationError):
            td.area_one_word(1, 0)
        with self.assertRaises(td.VerificationError):
            td.area_one_word(2, 2)
        with self.assertRaises(td.VerificationError):
            td.area_one_records(1)
        with self.assertRaises(td.VerificationError):
            td.six_coordinate_linear_obstruction(1)
        with self.assertRaises(td.VerificationError):
            td.typed_folded_coordinates("NENEINVALID")
        with self.assertRaises(td.VerificationError):
            td.build_analysis(8)

    def test_11_target_read_isolation_and_claim_boundaries(self):
        source = (ROOT / "src/typeb/transport/typed_dinv_fiber_obstruction.py").read_text()
        self.assertNotIn("load_targets", source)
        self.assertNotIn("polynomials.json", source)
        metadata = self.payload["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertTrue(metadata["non_area_global_coordinate_constructed"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_12_overwrite_tamper_readonly_and_optimized_mode(self):
        module = ROOT / "src/typeb/transport/typed_dinv_fiber_obstruction.py"
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "witness.json"
            subprocess.run([sys.executable, str(module), "--max-n", "2",
                            "--output", str(output)], cwd=ROOT, check=True,
                           capture_output=True, text=True)
            refused = subprocess.run([sys.executable, str(module), "--max-n", "2",
                                      "--output", str(output)], cwd=ROOT, check=False,
                                     capture_output=True, text=True)
            self.assertNotEqual(refused.returncode, 0)
            changed = json.loads(output.read_text())
            changed["summary"]["paths_checked"] += 1
            output.write_text(json.dumps(changed, ensure_ascii=False))
            with self.assertRaises(td.VerificationError):
                td.verify_witness(output)
        result = subprocess.run([sys.executable, str(VERIFIER), str(WITNESS)],
                                cwd=ROOT, check=True, capture_output=True, text=True)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["sha256"], SHA256)
        self.assertTrue(report["standard_library_only"])
        self.assertFalse(report["project_module_imported"])
        optimized = subprocess.run([sys.executable, "-O", str(VERIFIER), str(WITNESS)],
                                   cwd=ROOT, check=False, capture_output=True, text=True)
        self.assertNotEqual(optimized.returncode, 0)
        with tempfile.TemporaryDirectory() as directory:
            changed_path = Path(directory) / "changed.json"
            changed = dict(self.saved)
            changed["summary"] = dict(self.saved["summary"])
            changed["summary"]["typed_coordinate_checks"] += 1
            changed_path.write_text(json.dumps(changed, ensure_ascii=False))
            rejected = subprocess.run([sys.executable, str(VERIFIER), str(changed_path)],
                                      cwd=ROOT, check=False, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)

    def test_13_document_scope_and_previous_witness_preservation(self):
        text = THEOREM.read_text()
        self.assertIn("没有构造自然 area partner", text)
        self.assertIn("原问题、C002、自然 area partner", text)
        self.assertIn("非负整数", text)
        self.assertIn("不会相互抵消", text)
        self.assertIn("非线性", text)
        self.assertIn("面积一", text)
        self.assertIn("(n-1)^2+1", text)
        previous = ROOT / "见证/运输/folded-dinv-reversal-obstruction.json"
        self.assertEqual(hashlib.sha256(previous.read_bytes()).hexdigest(), ROUND98_SHA256)


if __name__ == "__main__":
    unittest.main()
