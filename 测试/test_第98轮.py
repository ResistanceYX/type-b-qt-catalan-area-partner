import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.coordinates import two_row
from typeb.rowmotion import band_refinement as br
from typeb.transport import folded_dinv_reversal_obstruction as fd


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/folded-dinv-reversal-obstruction.json"
VERIFIER = ROOT / "测试/只读折叠Dinv反转验证.py"
THEOREM = ROOT / "文档/定理/折叠Dinv反转轨道障碍.md"
SHA256 = "eb39d1f890cbeb1b2acf1d478227fe47fb7b6a12fe9bdf815bcfda6e2d73f53c"
BYTES = 287558
ROUND97_SHA256 = "847537412fca2294ccc073fc9038b9cf6fab59fa5320f7924627605b7a524b9a"


class Round98Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(WITNESS.read_text())
        cls.payload = fd.build_analysis(7)

    def test_01_witness_hash_and_deterministic_rebuild(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        self.assertEqual(self.saved, self.payload)
        result = fd.verify_witness()
        self.assertEqual(result["status"], "ok")
        self.assertEqual(result["sha256"], SHA256)
        self.assertTrue(result["non_area_global_coordinate_constructed"])
        self.assertFalse(result["natural_area_partner_claimed"])

    def test_02_complete_orders_distributions_and_band_counts(self):
        summary = self.payload["summary"]
        self.assertEqual(summary["paths_checked"], 4706)
        self.assertEqual(summary["folded_coordinate_checks"], 4706)
        self.assertEqual(summary["union_reversal_closure_checks"], 4706)
        self.assertEqual(summary["intersection_reversal_closure_checks"], 4706)
        self.assertEqual(summary["band_formula_checks"], 56)
        self.assertEqual(summary["symbolic_obstruction_checks"], 99)
        rows = self.payload["order_regression"]
        self.assertEqual([row["paths_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924, 3432])
        for row in rows:
            self.assertEqual(sum(term[3] for term in row["joint_area_U_I_distribution"]),
                             row["paths_checked"])
            self.assertEqual(len(row["band_records"]), 2 * row["n"])

    def test_03_raw_pair_set_is_not_reversal_stable(self):
        record = fd.folded_dinv_coordinates("NNEN")
        vector = tuple(record["area_vector"])
        self.assertEqual(vector, (0, 1, 1, 1))
        pairs = fd.dinv_pairs(vector)
        reflected = fd.reverse_pairs(4, pairs)
        self.assertNotEqual(pairs, reflected)
        self.assertEqual(len(pairs), 3)
        self.assertEqual(two_row.dinv_type_a(tuple(reversed(vector))), 6)
        with self.assertRaises(fd.VerificationError):
            fd.orbit_data(4, pairs)
        self.assertEqual(fd.orbit_data(4, pairs | reflected)["orbits"], 3)
        self.assertEqual(fd.orbit_data(4, pairs & reflected)["orbits"], 1)

    def test_04_band_pair_decomposition_and_formulas_through_order_thirty(self):
        checks = 0
        for n in range(2, 31):
            for r in range(2 * n):
                record = fd.folded_dinv_coordinates(br.principal_word(n, r))
                self.assertEqual(tuple(record["area_vector"]),
                                 fd.expected_band_area_vector(n, r))
                pairs = frozenset(tuple(pair) for pair in record["dinv_pairs"])
                reflected = frozenset(tuple(pair) for pair in record["reversed_dinv_pairs"])
                if r >= 1:
                    self.assertEqual((pairs, reflected), fd.band_pair_decomposition(n, r))
                self.assertEqual((record["union_orbits_U"], record["intersection_orbits_I"]),
                                 fd.band_folded_formulas(n, r))
                self.assertEqual(record["area"], br.band_area(n, r))
                checks += 1
        self.assertEqual(checks, sum(2 * n for n in range(2, 31)))

    def test_05_arbitrary_order_linear_obstruction_regression(self):
        for n in range(2, 101):
            obstruction = fd.linear_endpoint_obstruction(n)
            self.assertEqual(obstruction["unique_endpoint_survivor"],
                             {"alpha": 1, "beta": 0})
            self.assertEqual(obstruction["first_band_area"], n)
            self.assertEqual(obstruction["first_band_U"], n * n - 1)
            self.assertEqual(obstruction["high_band_area"], n * n - 1)
            self.assertEqual(obstruction["symmetry_would_force_high_value"], n)
            self.assertEqual(obstruction["high_band_required_partner_value"], 1)
            self.assertTrue(obstruction["all_uniform_linear_coordinates_fail"])

    def test_06_second_order_complete_records(self):
        records = self.payload["second_order_complete_records"]
        actual = {row["word"]: (row["area"], row["raw_dinv"],
                                row["union_orbits_U"], row["intersection_orbits_I"])
                  for row in records}
        expected = {
            "NENE": (0, 6, 4, 4),
            "NNEN": (2, 3, 3, 1),
            "NNEE": (1, 3, 2, 2),
            "NNNE": (3, 1, 1, 0),
            "NNNN": (4, 0, 0, 0),
            "NENN": (1, 4, 3, 2),
        }
        self.assertEqual(actual, expected)

    def test_07_endpoint_values_and_unique_high_area_path(self):
        for n in range(2, 9):
            zero = fd.folded_dinv_coordinates(br.principal_word(n, 0))
            full = fd.folded_dinv_coordinates(br.principal_word(n, 2 * n - 1))
            high = fd.folded_dinv_coordinates(br.principal_word(n, 2 * n - 2))
            self.assertEqual((zero["union_orbits_U"], zero["intersection_orbits_I"]),
                             (n * n, n * n))
            self.assertEqual((full["union_orbits_U"], full["intersection_orbits_I"]), (0, 0))
            self.assertEqual((high["union_orbits_U"], high["intersection_orbits_I"]), (1, 0))
            high_paths = [word for word in research.enumerate_paths(n)
                          if research.area(word) == n * n - 1]
            self.assertEqual(high_paths, [br.principal_word(n, 2 * n - 2)])

    def test_08_coordinates_are_not_functions_of_area(self):
        nnee = fd.folded_dinv_coordinates("NNEE")
        nenn = fd.folded_dinv_coordinates("NENN")
        self.assertEqual(nnee["area"], nenn["area"])
        self.assertNotEqual(nnee["union_orbits_U"], nenn["union_orbits_U"])
        found_i_counterexample = False
        for n in range(3, 5):
            by_area = {}
            for word in research.enumerate_paths(n):
                record = fd.folded_dinv_coordinates(word)
                key = (n, record["area"])
                if key in by_area and by_area[key] != record["intersection_orbits_I"]:
                    found_i_counterexample = True
                by_area[key] = record["intersection_orbits_I"]
        self.assertTrue(found_i_counterexample)

    def test_09_invalid_inputs_are_rejected(self):
        with self.assertRaises(fd.VerificationError):
            fd.validate_order(0)
        with self.assertRaises(fd.VerificationError):
            fd.reverse_pair(4, (2, 1))
        with self.assertRaises(fd.VerificationError):
            fd.dinv_pairs((0, -1))
        with self.assertRaises(fd.VerificationError):
            fd.folded_dinv_coordinates("NENEINVALID")
        with self.assertRaises(fd.VerificationError):
            fd.band_folded_formulas(2, 4)
        with self.assertRaises(fd.VerificationError):
            fd.band_pair_decomposition(2, 0)
        with self.assertRaises(fd.VerificationError):
            fd.linear_endpoint_obstruction(1)

    def test_10_target_read_isolation_and_claim_boundaries(self):
        source = (ROOT / "src/typeb/transport/folded_dinv_reversal_obstruction.py").read_text()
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

    def test_11_overwrite_refusal_and_substantive_tamper_rejection(self):
        module = ROOT / "src/typeb/transport/folded_dinv_reversal_obstruction.py"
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
            with self.assertRaises(fd.VerificationError):
                fd.verify_witness(output)

    def test_12_readonly_verifier_tamper_and_optimized_mode(self):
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
            changed["summary"]["folded_coordinate_checks"] += 1
            changed_path.write_text(json.dumps(changed, ensure_ascii=False))
            rejected = subprocess.run([sys.executable, str(VERIFIER), str(changed_path)],
                                      cwd=ROOT, check=False, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)

    def test_13_document_scope_and_previous_witness_preservation(self):
        text = THEOREM.read_text()
        self.assertIn("没有构造自然 area partner", text)
        self.assertIn("原问题、C002、自然 area partner", text)
        self.assertIn("不能", text)
        self.assertIn("直接对", text)
        self.assertIn("非线性", text)
        self.assertIn("不会相互抵消", text)
        previous = ROOT / "见证/运输/rowvacuation-dihedral-obstruction.json"
        self.assertEqual(hashlib.sha256(previous.read_bytes()).hexdigest(), ROUND97_SHA256)


if __name__ == "__main__":
    unittest.main()
