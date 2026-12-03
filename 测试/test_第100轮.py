import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import band_refinement as br
from typeb.transport import central_dyck_cell_fold as cf
from typeb.transport import folded_dinv_reversal_obstruction as fd


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/central-dyck-cell-fold.json"
VERIFIER = ROOT / "测试/只读中心Dyck图格折叠验证.py"
THEOREM = ROOT / "文档/定理/中心闭包Dyck图格折叠障碍.md"
SHA256 = "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"
BYTES = 413659
ROUND98_SHA256 = "eb39d1f890cbeb1b2acf1d478227fe47fb7b6a12fe9bdf815bcfda6e2d73f53c"
ROUND99_SHA256 = "d673ec86130fa7a1f1a159fc758d42c1e934b3b8bd6ff55e340deb4c1faa548f"


class Round100Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(WITNESS.read_text())
        cls.payload = cf.build_analysis(7)

    def test_01_witness_hash_and_deterministic_rebuild(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        self.assertEqual(self.saved, self.payload)
        result = cf.verify_witness()
        self.assertEqual(result["status"], "ok")
        self.assertEqual(result["sha256"], SHA256)
        self.assertTrue(result["non_area_global_coordinate_constructed"])
        self.assertFalse(result["natural_area_partner_claimed"])
        self.assertFalse(result["target_file_read"])

    def test_02_complete_orders_and_certificate_counts(self):
        summary = self.payload["summary"]
        self.assertEqual(summary["paths_checked"], 4706)
        self.assertEqual(summary["arm_leg_pair_identity_checks"], 4706)
        self.assertEqual(summary["self_conjugacy_checks"], 4706)
        self.assertEqual(summary["doubled_global_partition_identity_checks"], 4706)
        self.assertEqual(summary["strict_upper_identity_checks"], 4706)
        self.assertEqual(summary["four_coordinate_checks"], 18824)
        self.assertEqual(summary["band_formula_checks"], 56)
        self.assertEqual(summary["extended_band_formula_checks"], 928)
        self.assertEqual(summary["second_order_complete_records"], 6)
        self.assertEqual(summary["second_order_obstructions"], 4)
        self.assertEqual(summary["endpoint_certificates"], 99)
        rows = self.payload["order_regression"]
        self.assertEqual([row["paths_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924, 3432])
        for row in rows:
            self.assertEqual(sum(term[5] for term in row["joint_local_distribution"]),
                             row["paths_checked"])
            self.assertEqual(len(row["band_records"]), 2 * row["n"])

    def test_03_doubled_diagram_and_arm_leg_identities(self):
        for n in range(1, 6):
            for word in research.enumerate_paths(n):
                record = cf.local_fold_coordinates(word)
                gamma = tuple(record["gamma"])
                mu = tuple(record["mu"])
                self.assertEqual(cf.conjugate_partition(gamma), gamma)
                self.assertEqual(cf.double_strict_partition(mu), gamma)
                self.assertEqual(cf.strict_upper_partition(gamma), mu)
                self.assertEqual(tuple(record["nu"]), mu)
                vector = tuple(record["area_vector"])
                self.assertEqual(record["q_cell_count"], len(fd.dinv_pairs(vector)))
                self.assertEqual(record["raw_dinv"], record["q_cell_count"])
                self.assertEqual(sum(mu), n * n - record["area"])

    def test_04_nnee_correction_and_coordinates_not_renaming_round98(self):
        record = cf.local_fold_coordinates("NNEE")
        self.assertEqual(record["area"], 1)
        self.assertEqual(record["gamma"], [2, 2])
        self.assertEqual(record["mu"], [2, 1])
        self.assertEqual(record["nu"], [2, 1])
        self.assertNotEqual(record["mu"], [1])
        other = cf.local_fold_coordinates("NNEN")
        old = fd.folded_dinv_coordinates("NNEN")
        self.assertEqual((old["union_orbits_U"], old["intersection_orbits_I"]), (3, 1))
        self.assertEqual((other["s_union"], other["s_intersection"]), (2, 2))
        self.assertNotEqual((other["s_union"], other["s_intersection"]),
                            (old["union_orbits_U"], old["intersection_orbits_I"]))

    def test_05_principal_band_formula_through_order_thirty(self):
        checks = 0
        for n in range(2, 31):
            for r in range(2 * n):
                certificate = cf.band_certificate(n, r)
                expected = cf.band_formula(n, r)
                size = 2 * n - r
                self.assertEqual(expected, size * size // 4)
                self.assertEqual(certificate["values"], [expected] * 4)
                self.assertEqual(certificate["gamma"], list(range(size - 1, 0, -1)))
                self.assertEqual(certificate["area"], br.band_area(n, r))
                self.assertEqual(certificate["area"] + expected, n * n)
                record = cf.local_fold_coordinates(br.principal_word(n, r))
                self.assertEqual([record[label] for label in cf.LABELS], [expected] * 4)
                checks += 1
        self.assertEqual(checks, 928)

    def test_06_endpoint_values_and_second_order_complete_records(self):
        for n in range(2, 101):
            certificate = cf.endpoint_certificate(n)
            self.assertTrue(certificate["all_three_necessary_conditions_pass"])
            endpoints = certificate["endpoints"]
            self.assertEqual(endpoints["Z_n"]["all_four_values"], n * n)
            self.assertEqual(endpoints["F_n"]["all_four_values"], 0)
            self.assertEqual(endpoints["H_n"]["all_four_values"], 1)
        actual = {
            row["word"]: (row["area"], row["gamma"], row["mu"], row["nu"],
                          row["s_plus"], row["s_minus"], row["s_union"],
                          row["s_intersection"])
            for row in self.payload["second_order_complete_records"]
        }
        expected = {
            "NENE": (0, [3, 2, 1], [3, 1], [3, 1], 4, 4, 4, 4),
            "NNEE": (1, [2, 2], [2, 1], [2, 1], 2, 3, 3, 2),
            "NENN": (1, [3, 1, 1], [3], [3], 3, 2, 3, 2),
            "NNEN": (2, [2, 1], [2], [2], 2, 2, 2, 2),
            "NNNE": (3, [1], [1], [1], 1, 1, 1, 1),
            "NNNN": (4, [], [], [], 0, 0, 0, 0),
        }
        self.assertEqual(actual, expected)

    def test_07_exact_order_two_joint_symmetry_obstructions(self):
        obstructions = cf.second_order_symmetry_obstruction()
        actual = {
            row["coordinate"]: (row["term"], row["term_coefficient"],
                                row["required_transpose"], row["transpose_coefficient"])
            for row in obstructions
        }
        expected = {
            "s_plus": ([1, 2], 1, [2, 1], 0),
            "s_minus": ([1, 2], 1, [2, 1], 0),
            "s_union": ([1, 3], 2, [3, 1], 1),
            "s_intersection": ([3, 1], 1, [1, 3], 0),
        }
        self.assertEqual(actual, expected)
        for row in obstructions:
            self.assertTrue(row["joint_q_t_symmetry_fails"])
            self.assertNotEqual(row["term_coefficient"], row["transpose_coefficient"])

    def test_08_orbit_count_has_two_independent_implementations(self):
        for word in research.enumerate_paths(3):
            record = cf.local_fold_coordinates(word, include_cells=True)
            cells = frozenset(tuple(cell) for cell in record["q_cells"])
            for subset, prefix in ((cells | cf.transpose_cells(cells), "union"),
                                   (cells & cf.transpose_cells(cells), "intersection")):
                data = cf.cell_orbit_data(subset)
                self.assertEqual(data["orbits"], record["s_" + prefix])
                self.assertEqual(data["cell_count"], record[prefix + "_cell_count"])
                self.assertEqual(data["fixed_cells"], record[prefix + "_fixed_cells"])
                remaining = set(subset)
                deleted = 0
                while remaining:
                    cell = remaining.pop()
                    remaining.discard((cell[1], cell[0]))
                    deleted += 1
                self.assertEqual(deleted, data["orbits"])

    def test_09_invalid_inputs_are_rejected(self):
        with self.assertRaises(cf.VerificationError):
            cf.validate_order(0)
        with self.assertRaises(cf.VerificationError):
            cf.dyck_partition((0,))
        with self.assertRaises(cf.VerificationError):
            cf.dyck_partition((0, -1))
        with self.assertRaises(cf.VerificationError):
            cf.strict_upper_partition((3, 1))
        with self.assertRaises(cf.VerificationError):
            cf.double_strict_partition((2, 2))
        with self.assertRaises(cf.VerificationError):
            cf.transpose_cells({(0, 1)})
        with self.assertRaises(cf.VerificationError):
            cf.cell_orbit_data(frozenset({(0, 1)}))
        with self.assertRaises(cf.VerificationError):
            cf.local_fold_coordinates("NENEINVALID")
        with self.assertRaises(cf.VerificationError):
            cf.band_formula(2, 4)
        with self.assertRaises(cf.VerificationError):
            cf.endpoint_certificate(1)
        with self.assertRaises(cf.VerificationError):
            cf.build_analysis(8)

    def test_10_target_read_isolation_and_claim_boundaries(self):
        source = (ROOT / "src/typeb/transport/central_dyck_cell_fold.py").read_text()
        self.assertNotIn("load_targets", source)
        self.assertNotIn("polynomials.json", source)
        metadata = self.payload["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertTrue(metadata["initial_nu_neq_mu_claim_corrected"])
        self.assertTrue(metadata["non_area_global_coordinate_constructed"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["new_chain_constructed"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_11_overwrite_tamper_readonly_and_optimized_mode(self):
        module = ROOT / "src/typeb/transport/central_dyck_cell_fold.py"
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
            with self.assertRaises(cf.VerificationError):
                cf.verify_witness(output)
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
            changed["summary"]["four_coordinate_checks"] += 1
            changed_path.write_text(json.dumps(changed, ensure_ascii=False))
            rejected = subprocess.run([sys.executable, str(VERIFIER), str(changed_path)],
                                      cwd=ROOT, check=False, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)

    def test_12_document_scope_and_correction_record(self):
        text = THEOREM.read_text()
        self.assertIn("没有构造自然 area partner", text)
        self.assertIn("原问题、C002、自然 area partner", text)
        self.assertIn("非线性", text)
        self.assertIn("NNEE", text)
        self.assertIn("初始研究日志", text)
        self.assertIn("已纠正", text)
        self.assertIn("double", text)
        log = (ROOT / "思维过程/第100轮-2026-12-02.md").read_text()
        self.assertIn("纠错", log)
        self.assertIn("正式模块", log)
        self.assertIn("第106节", log)

    def test_13_round98_and_round99_witnesses_are_unchanged(self):
        round98 = ROOT / "见证/运输/folded-dinv-reversal-obstruction.json"
        round99 = ROOT / "见证/运输/typed-dinv-fiber-obstruction.json"
        self.assertEqual(hashlib.sha256(round98.read_bytes()).hexdigest(), ROUND98_SHA256)
        self.assertEqual(hashlib.sha256(round99.read_bytes()).hexdigest(), ROUND99_SHA256)


if __name__ == "__main__":
    unittest.main()
