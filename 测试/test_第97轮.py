import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import band_refinement as br
from typeb.transport import astb_balanced_area as astb
from typeb.transport import rowvacuation_dihedral_obstruction as rvac


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/rowvacuation-dihedral-obstruction.json"
VERIFIER = ROOT / "测试/只读Rowvacuation二面体验证.py"
THEOREM = ROOT / "文档/定理/Rowvacuation二面体面积复合障碍.md"
SHA256 = "847537412fca2294ccc073fc9038b9cf6fab59fa5320f7924627605b7a524b9a"
BYTES = 11081
ROUND96_SHA256 = "8602091f1e3191bbdec5f96defe6ee28b774ed08bde771517c0816e355853cd1"


class Round97Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(WITNESS.read_text())
        cls.payload = rvac.build_analysis(7)

    def test_01_witness_hash_and_deterministic_rebuild(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        self.assertEqual(self.saved, self.payload)
        result = rvac.verify_witness()
        self.assertEqual(result["status"], "ok")
        self.assertEqual(result["sha256"], SHA256)

    def test_02_complete_orders_and_group_counts(self):
        summary = self.payload["summary"]
        self.assertEqual(summary["paths_checked"], 4706)
        self.assertEqual(summary["rowvacuation_involution_checks"], 4706)
        self.assertEqual(summary["dihedral_relation_checks"], 4706)
        self.assertEqual(summary["folded_narayana_symmetry_checks"], 4706)
        self.assertEqual(summary["independent_type_a_toggle_checks"], 98)
        self.assertEqual(summary["independent_type_b_toggle_checks"], 98)
        self.assertEqual(summary["band_action_checks"], 56)
        self.assertEqual(summary["group_area_composites_audited"], 110)
        self.assertEqual([row["distinct_group_elements"]
                          for row in self.payload["order_regression"]],
                         [2, 8, 12, 16, 20, 24, 28])
        for row in self.payload["order_regression"][1:]:
            endpoint = row["endpoint_audit"]
            n = row["n"]
            self.assertEqual(endpoint["pure_rotation_endpoint_survivors"], [])
            self.assertEqual(endpoint["rowvacuation_coset_endpoint_survivors"], [2 * n - 2])
            self.assertEqual(endpoint["candidate_at_high"][0]["area_at_H"], n)

    def test_03_interval_formula_matches_two_independent_toggle_models(self):
        checked = 0
        for n in range(1, 5):
            lookup = {research.path_cells(word): word for word in research.enumerate_paths(n)}
            for word in research.enumerate_paths(n):
                antichain = astb.lifted_antichain(word)
                formula = rvac.type_a_rowvacuation(2 * n, antichain)
                self.assertEqual(rvac.type_a_toggle_rowvacuation(2 * n, antichain), formula)
                image = rvac.rowvacuation_word(word, lookup)
                self.assertEqual(rvac.type_b_toggle_rowvacuation(word, lookup), image)
                self.assertEqual(rvac.folded_antichain_cardinality(n, antichain)
                                 + rvac.folded_antichain_cardinality(n, formula), n)
                checked += 1
        self.assertEqual(checked, 98)

    def test_04_band_action_regression_through_order_thirty(self):
        checks = 0
        for n in range(2, 31):
            for r in range(2 * n):
                word = br.principal_word(n, r)
                antichain = astb.lifted_antichain(word)
                image_antichain = rvac.type_a_rowvacuation(2 * n, antichain)
                image_ideal = rvac.type_b_ideal_from_lifted_antichain(n, image_antichain)
                expected_r = 1 if r == 0 else (2 * n - r + 1) % (2 * n)
                self.assertEqual(image_ideal, br.band_ideal(n, expected_r), (n, r))
                self.assertEqual(research.area(word), rvac.band_area(n, r))
                checks += 1
        self.assertEqual(checks, sum(2 * n for n in range(2, 31)))

    def test_05_arbitrary_order_symbolic_obstruction_regression(self):
        for n in range(2, 101):
            zero = br.principal_word(n, 0)
            full = br.principal_word(n, 2 * n - 1)
            high = br.principal_word(n, 2 * n - 2)
            self.assertEqual((zero, full, high),
                             ("NE" * n, "N" * (2 * n), "N" * (2 * n - 1) + "E"))
            self.assertEqual(rvac.band_area(n, 2 * n - 1), n * n)
            self.assertEqual(rvac.band_area(n, 2 * n - 2), n * n - 1)
            survivor = 2 * n - 2
            high_image_band = (survivor + 3) % (2 * n)
            self.assertEqual(high_image_band, 1)
            self.assertEqual(rvac.band_area(n, high_image_band), n)
            self.assertNotEqual(n, 1)

    def test_06_second_order_complete_records(self):
        records = self.payload["second_order_complete_records"]
        self.assertEqual(len(records), 6)
        actual = {row["word"]: (row["rowvacuation_word"], row["rowvacuation_area"])
                  for row in records}
        expected = {
            "NENE": ("NNEN", 2),
            "NNEN": ("NENE", 0),
            "NNEE": ("NENN", 1),
            "NNNE": ("NNNN", 4),
            "NNNN": ("NNNE", 3),
            "NENN": ("NNEE", 1),
        }
        self.assertEqual(actual, expected)
        high = next(row for row in records if row["word"] == "NNNE")
        self.assertEqual(high["endpoint_candidate_R2V_word"], "NNEN")
        self.assertEqual(high["endpoint_candidate_R2V_area"], 2)

    def test_07_relation_is_anti_commutation_not_commutation(self):
        n = 2
        paths = research.enumerate_paths(n)
        lookup = {research.path_cells(word): word for word in paths}
        rowmotion = astb.rowmotion_map(n)
        inverse = {image: word for word, image in rowmotion.items()}
        rowvacuation = {word: rvac.rowvacuation_word(word, lookup) for word in paths}
        for word in paths:
            self.assertEqual(rowvacuation[rowmotion[word]], inverse[rowvacuation[word]])
        witnesses = [word for word in paths
                     if rowvacuation[rowmotion[word]] != rowmotion[rowvacuation[word]]]
        self.assertTrue(witnesses)
        self.assertNotEqual(rowvacuation["NENE"], "NNNN")

    def test_08_invalid_inputs_are_rejected(self):
        with self.assertRaises(rvac.VerificationError):
            rvac.validate_order(0)
        with self.assertRaises(rvac.VerificationError):
            rvac.type_a_rowvacuation(4, frozenset({(1, 3), (2, 3)}))
        with self.assertRaises(rvac.VerificationError):
            rvac.folded_antichain_cardinality(2, frozenset({(1, 2)}))
        with self.assertRaises(rvac.VerificationError):
            rvac.band_area(2, 4)
        with self.assertRaises(rvac.VerificationError):
            rvac.type_b_ideal_from_lifted_antichain(2, frozenset({(1, 2)}))

    def test_09_target_read_isolation(self):
        source = (ROOT / "src/typeb/transport/rowvacuation_dihedral_obstruction.py").read_text()
        self.assertNotIn("load_targets", source)
        self.assertNotIn("polynomials.json", source)
        metadata = self.payload["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])

    def test_10_overwrite_refusal_and_substantive_tamper_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "witness.json"
            subprocess.run([sys.executable, str(ROOT / "src/typeb/transport/rowvacuation_dihedral_obstruction.py"),
                            "--max-n", "2", "--output", str(output)],
                           cwd=ROOT, check=True, capture_output=True, text=True)
            refused = subprocess.run([sys.executable,
                                      str(ROOT / "src/typeb/transport/rowvacuation_dihedral_obstruction.py"),
                                      "--max-n", "2", "--output", str(output)],
                                     cwd=ROOT, check=False, capture_output=True, text=True)
            self.assertNotEqual(refused.returncode, 0)
            changed = json.loads(output.read_text())
            changed["summary"]["paths_checked"] += 1
            output.write_text(json.dumps(changed, ensure_ascii=False))
            with self.assertRaises(rvac.VerificationError):
                rvac.verify_witness(output)

    def test_11_readonly_verifier_tamper_and_optimized_mode(self):
        result = subprocess.run([sys.executable, str(VERIFIER), str(WITNESS)],
                                cwd=ROOT, check=True, capture_output=True, text=True)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["sha256"], SHA256)
        optimized = subprocess.run([sys.executable, "-O", str(VERIFIER), str(WITNESS)],
                                   cwd=ROOT, check=False, capture_output=True, text=True)
        self.assertNotEqual(optimized.returncode, 0)
        with tempfile.TemporaryDirectory() as directory:
            changed_path = Path(directory) / "changed.json"
            changed = dict(self.saved)
            changed["summary"] = dict(self.saved["summary"])
            changed["summary"]["dihedral_relation_checks"] += 1
            changed_path.write_text(json.dumps(changed, ensure_ascii=False))
            rejected = subprocess.run([sys.executable, str(VERIFIER), str(changed_path)],
                                      cwd=ROOT, check=False, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)

    def test_12_boundaries_and_previous_witness_preservation(self):
        text = THEOREM.read_text()
        self.assertIn("不是本轮最初寻找的非面积全局坐标", text)
        self.assertIn("没有构造自然area partner", text)
        self.assertIn("没有解决原问题", text)
        self.assertIn("反交换关系，不是", text)
        self.assertFalse(self.payload["metadata"]["non_area_global_coordinate_constructed"])
        self.assertFalse(self.payload["metadata"]["natural_area_partner_constructed"])
        self.assertFalse(self.payload["metadata"]["original_problem_solved"])
        previous = ROOT / "见证/运输/astb-bottom-record-transport.json"
        self.assertEqual(hashlib.sha256(previous.read_bytes()).hexdigest(), ROUND96_SHA256)


if __name__ == "__main__":
    unittest.main()
