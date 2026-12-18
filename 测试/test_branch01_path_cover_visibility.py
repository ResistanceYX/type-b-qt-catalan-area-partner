from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_path_cover_visibility as subject

ROOT = Path(__file__).resolve().parents[1]
INDEPENDENT_PATH = ROOT / "测试/只读分支01第079轮路径覆盖可见性验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的非标记路径覆盖与混合复合.md"
RECORD = ROOT / "思维过程/分支01/第079轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_WITNESS = "008144ee736242d7e686c310ee43707715651324f8891cb76cf0e54676d8b61a"
EXPECTED_ROWS = "efd9b1f9b39525bd4d10f75ae8148ef803f9b11cdc49f3e0d0b450a7095bbd25"
EXPECTED_BINARY_ROWS = "a8a29aa69ce1e29c11ce76ba30c95bb29a13b57b1a83f7a7d466f44e234c37d5"
PREVIOUS078 = {
    "src/typeb/transport/branch01_composition_visibility.py": "ed6d7d500e1c2e8bdf8f35a1de294fd3fecd18606441ca2ef6294c01ece13c90",
    "测试/只读分支01第078轮模型复合可见性验证.py": "641c61784a9369697fb1abe0dd8d49079edbb6aea63ba7d2d5938e325716de45",
    "文档/分支01/定理/横超射线值的模型复合与可见性输运.md": "a7ea23932177d0813d0d291770191453c0024f29d7d5d991370f9d734139122a",
    "思维过程/分支01/第078轮-2026-12-14.md": "de6c733838a9ff138f679d21726a185ad575ccdfbe8525a49dcfa0bae4a4db22",
    "见证/运输/branch01-composition-visibility.json": "65387189390cd08e6346a4fd262a593f8dd9bd58920eb18e5febf6d83cc98aae",
}
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": str(ROOT / "src")}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_independent():
    spec = importlib.util.spec_from_file_location("round079_test_independent", INDEPENDENT_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class PathCoverVisibilityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.dont_write_bytecode = True
        cls.audit = subject.build_audit()
        cls.census = cls.audit["finite_path_cover_census"]
        cls.binary = cls.audit["binary_branch_census"]
        cls.mixed = cls.audit["mixed_composition_certificates"]

    def run_cli(self, endpoint, *args, raw=None):
        completed = subprocess.run(
            [sys.executable, str(endpoint), *map(str, args)], cwd=ROOT, env=ENV,
            input=raw, capture_output=True, timeout=180,
        )
        self.assertEqual(completed.returncode, 0, completed.stderr.decode())
        self.assertEqual(completed.stderr, b"")
        return completed.stdout

    def sample(self):
        return {
            "schema": subject.INPUT_SCHEMA,
            "shared_prefix": ["1", "1/2", "1/4"],
            "increment_prefix": ["0", "1", "1/2"],
            "a_prefix": [1, 1, 0],
            "b_prefix": [0, 1, 1],
            "level": "3/2",
        }

    def test_01_theorem_and_research_boundaries(self):
        theorem = THEOREM.read_text(encoding="utf-8")
        record = RECORD.read_text(encoding="utf-8")
        for token in (
            "B01-T198", "B01-T199", "共享节点", "w(R)-C", "\\tau(R)=c(R)",
            "k_n=n+\\lceil nc_n\\rceil", "d_{t_n}(S_n)=c_n", "局部非负",
            "正局部gap块", "连续单射", "0101", "0011", "前缀-only", "有限目标审计",
            "第080轮",
        ):
            self.assertIn(token, theorem)
        self.assertIn("不能分解为逐坐标独立", theorem)
        self.assertIn("不声称任意非标记模型已经分类", theorem)
        self.assertIn("开始分支01第079轮", record)
        self.assertIn("不集中执行全仓测试", record)
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)

    def test_02_source_file_access_and_solver_constraints(self):
        main_source = Path(subject.__file__).read_text(encoding="utf-8")
        independent_source = INDEPENDENT_PATH.read_text(encoding="utf-8")
        self.assertIn('WITNESS.open("xb")', main_source)
        self.assertNotIn("--force", main_source)
        for forbidden in ("scipy", "ortools", "z3", "sympy", "np.linalg"):
            self.assertNotIn(forbidden, main_source)
            self.assertNotIn(forbidden, independent_source)
        self.assertNotIn("import typeb", independent_source)
        self.assertNotIn("--write-witness", independent_source)
        self.assertNotIn('open("xb")', independent_source)
        build_source = main_source.split("def build_audit():", 1)[1].split("def audit_payload", 1)[0]
        self.assertNotIn("read_witness", build_source)
        self.assertNotIn("read_bytes", build_source)
        self.assertFalse(self.audit["construction"]["reads_saved_target"])
        self.assertFalse(self.audit["construction"]["solver_used"])
        self.assertFalse(self.audit["construction"]["full_shared_sum_fabricated"])

    def test_03_exact_path_certificate_and_external_sample(self):
        result = subject.analyze_target(self.sample())
        self.assertEqual(result["local_gaps"], ["0", "3/2", "1/2"])
        self.assertEqual(result["prefix"]["threshold_lower"], "2")
        self.assertEqual(result["prefix"]["full_shared_summability"], "external_promise")
        self.assertFalse(result["prefix"]["full_shared_sum_numeric"])
        certificate = result["path_certificate"]
        self.assertEqual(certificate["time_exponent"], 9)
        self.assertEqual(certificate["time"], "512")
        self.assertEqual(certificate["base_cost_offset"], "5633/512")
        self.assertEqual(certificate["direction_cost"], "1/512")
        self.assertEqual(certificate["optimal_ray_offset"], "5121/512")
        self.assertEqual(certificate["gap"], "2")
        self.assertEqual(certificate["time_relative_ratio"], "1/256")
        self.assertEqual(certificate["value_relative_upper_bound"], "1024/5121")
        self.assertEqual(result["visibility"]["absolute_level"], "nonmember")
        self.assertEqual(result["visibility"]["exact_sequence"], "no")
        at_level = self.sample()
        at_level["level"] = "2"
        self.assertEqual(subject.analyze_target(at_level)["visibility"]["absolute_level"], "undetermined")
        zero = {
            "schema": subject.INPUT_SCHEMA, "shared_prefix": ["0", "0"],
            "increment_prefix": ["0", "0"], "a_prefix": [1, 0],
            "b_prefix": [1, 1], "level": "0",
        }
        answer = subject.analyze_target(zero)
        self.assertEqual(answer["prefix"]["threshold_lower"], "0")
        self.assertTrue(answer["path_certificate"]["exact_optimal"])
        self.assertEqual(answer["visibility"]["exact_sequence"], "undetermined")

    def test_04_input_validation_on_both_ends(self):
        independent = load_independent()
        self.assertEqual(independent.evaluate(self.sample()), subject.analyze_target(self.sample()))
        invalid = []
        invalid.append(dict(self.sample(), schema="wrong"))
        invalid.append(dict(self.sample(), unknown=0))
        invalid.append(dict(self.sample(), level="-1"))
        for field, value in (("shared_prefix", 0.5), ("shared_prefix", True),
                             ("shared_prefix", "-1"), ("increment_prefix", 0.5),
                             ("increment_prefix", True), ("increment_prefix", "-1")):
            view = self.sample()
            view[field][0] = value
            invalid.append(view)
        for field, value in (("a_prefix", True), ("b_prefix", 2)):
            view = self.sample()
            view[field][0] = value
            invalid.append(view)
        view = self.sample()
        view["a_prefix"][0] = view["b_prefix"][0] = 0
        invalid.append(view)
        view = self.sample()
        view["a_prefix"][1] = 0
        invalid.append(view)
        for field in ("shared_prefix", "increment_prefix", "a_prefix", "b_prefix"):
            view = self.sample()
            view[field] = view[field][:-1]
            invalid.append(view)
        for view in invalid:
            with self.assertRaises(ValueError):
                subject.analyze_target(view)
            with self.assertRaises(ValueError):
                independent.evaluate(view)
        raw = json.dumps(self.sample(), separators=(",", ":")).encode()
        duplicate = raw.replace(b'"level":"3/2"', b'"level":"3/2","level":"3/2"')
        with self.assertRaises(ValueError):
            subject.analyze_input_bytes(duplicate)
        with self.assertRaises(ValueError):
            independent.analyze_bytes(duplicate)
        open_last = {
            "schema": subject.INPUT_SCHEMA, "shared_prefix": ["1"],
            "increment_prefix": ["2"], "a_prefix": [1], "b_prefix": [0], "level": "0",
        }
        self.assertEqual(subject.analyze_target(open_last)["prefix"]["threshold_lower"], "0")
        self.assertEqual(independent.evaluate(open_last)["prefix"]["threshold_lower"], "0")

    def test_05_finite_path_cover_census(self):
        expected = {
            "family_pair_count": 15, "distinct_cover_prefix_count": 88,
            "view_count": 1320, "nonempty_view_count": 1305,
            "weight_prefix_formula_check_count": 2640,
            "local_gap_identity_check_count": 1320, "path_gap_identity_check_count": 1320,
            "relative_bound_check_count": 2610, "baseline_extension_check_count": 1320,
            "level_query_count": 5280, "level_soundness_check_count": 5280,
            "level_member": 0, "level_nonmember": 4283, "level_undetermined": 997,
            "exact_visibility_yes": 0, "exact_visibility_no": 1245,
            "exact_visibility_undetermined": 75, "exact_optimal_certificate_count": 75,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.census[key], value, key)
        self.assertEqual(self.census["cover_counts_by_length"], [1, 3, 8, 21, 55])
        self.assertEqual(self.census["all_rows_sha256"], EXPECTED_ROWS)
        self.assertEqual(len(self.census["per_family_pairs"]), 15)
        self.assertTrue(all(row["counts"]["view_count"] == 88
                            for row in self.census["per_family_pairs"]))

    def test_06_binary_branch_and_coupling_counterexample(self):
        expected = {
            "family_pair_count": 15, "view_count": 465,
            "cover_validity_check_count": 465, "cost_formula_check_count": 465,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.binary[key], value, key)
        self.assertEqual(self.binary["all_rows_sha256"], EXPECTED_BINARY_ROWS)
        coupling = self.audit["coupling_examples"]
        self.assertTrue(coupling["same_activation_count"])
        self.assertTrue(coupling["costs_differ"])
        first, second = coupling["rows"]
        self.assertEqual(first["sequence"], "0101")
        self.assertEqual(first["threshold"], "5/16")
        self.assertEqual(first["run_starts"], [2, 4])
        self.assertEqual(second["sequence"], "0011")
        self.assertEqual(second["threshold"], "1/8")
        self.assertEqual(second["run_starts"], [3])
        self.assertTrue(self.audit["binary_branch_laws"]["continuous"])
        self.assertTrue(self.audit["binary_branch_laws"]["injective"])
        self.assertFalse(self.audit["binary_branch_laws"]["position_independent_marker_cost"])

    def test_07_mixed_composition_and_common_cutoff(self):
        self.assertEqual(self.mixed["sample_count"], 4)
        self.assertEqual(self.mixed["gap_identity_check_count"], 4)
        self.assertEqual(self.mixed["relative_bound_check_count"], 8)
        self.assertEqual(self.mixed["component_types"],
                         ["non_marker_path_cover", "independent_marker_edges"])
        first = self.mixed["rows"][0]
        self.assertEqual(first["path_cost"], "9/2")
        self.assertEqual(first["marker_cost"], "1")
        self.assertEqual(first["total_cost"], "11/2")
        certificate = first["certificate"]
        self.assertEqual(certificate["time_exponent"], 7)
        self.assertEqual(certificate["base_cost_offset"], "1249/64")
        self.assertEqual(certificate["optimal_ray_offset"], "1025/64")
        self.assertEqual(certificate["baseline_sum"], "1")
        self.assertEqual(certificate["gap"], "11/2")
        self.assertEqual(certificate["time_relative_ratio"], "11/256")
        self.assertLessEqual(Fraction(certificate["value_relative_ratio"]), Fraction(1, 2))
        for row in self.mixed["rows"]:
            n = row["length"]
            cert = row["certificate"]
            self.assertEqual(cert["gap"], row["total_cost"])
            self.assertLessEqual(Fraction(cert["time_relative_ratio"]), Fraction(1, n))
            self.assertLessEqual(Fraction(cert["value_relative_ratio"]), Fraction(1, 2 * n))

    def test_08_threshold_visibility_left_germ_and_prefix_sharpness(self):
        laws = self.audit["path_cover_laws"]
        self.assertEqual(laws["extended_threshold"], "sum_i h_i")
        self.assertEqual(laws["exact_visible_locus"], "c(R)=0")
        self.assertEqual(laws["time_and_value_visible_locus"], "all zero-direction path covers")
        self.assertIn("infinitely many positive local-gap blocks", laws["left_germ"])
        self.assertEqual(laws["lower_bound_method"],
                         "finite path-prefix cylinders plus nonnegative local gaps")
        self.assertFalse(self.audit["certificate_assumptions"]["independent_marker_support_argument_reused"])
        self.assertFalse(self.audit["certificate_assumptions"]["finite_prefix_validates_tail_claim"])
        for result in self.audit["external_examples"]:
            visibility = result["visibility"]
            self.assertFalse(visibility["member_certificate_from_prefix_only"])
            self.assertFalse(visibility["yes_certificate_from_prefix_only"])
            self.assertFalse(visibility["finite_member_eventually_decidable"])
            self.assertFalse(visibility["zero_threshold_eventually_decidable_from_prefix_only"])
            self.assertNotEqual(visibility["absolute_level"], "member")
            self.assertNotEqual(visibility["exact_sequence"], "yes")
        self.assertEqual(self.audit["external_examples"][2]["visibility"]["absolute_level"],
                         "undetermined")

    def test_09_independent_full_audit_byte_equality(self):
        independent = load_independent()
        other = independent.build()
        self.assertEqual(independent.packed(other), subject.canonical_bytes(self.audit))
        self.assertEqual(
            independent.packed(independent.payload(other)),
            subject.canonical_bytes(subject.audit_payload(self.audit)),
        )
        print("FULL_AUDIT_EQUAL", independent.packed(other) == subject.canonical_bytes(self.audit))

    def test_10_witness_cli_replay_and_external_routes(self):
        if not subject.WITNESS.exists():
            self.skipTest("unique witness has not been created")
        saved = subject.read_witness()
        self.assertEqual(sha(subject.canonical_bytes(saved)), EXPECTED_WITNESS)
        expected = subject.canonical_bytes(subject.audit_payload(saved)) + b"\n"
        main_verify = self.run_cli(Path(subject.__file__), "--verify")
        independent_replay = self.run_cli(INDEPENDENT_PATH, "--replay")
        self.assertEqual(main_verify, expected)
        self.assertEqual(independent_replay, expected)
        raw = subject.canonical_bytes(self.sample())
        with tempfile.TemporaryDirectory(prefix="round079-test-") as folder:
            path = Path(folder) / "input.json"
            path.write_bytes(raw)
            outputs = [
                self.run_cli(Path(subject.__file__), "--analyze", path),
                self.run_cli(INDEPENDENT_PATH, "--analyze", path),
                self.run_cli(Path(subject.__file__), "--analyze", "-", raw=raw),
                self.run_cli(INDEPENDENT_PATH, "--analyze", "-", raw=raw),
            ]
        self.assertEqual(len(set(outputs)), 1)
        self.assertEqual(json.loads(outputs[0])["prefix"]["threshold_lower"], "2")

    def test_11_unique_witness_and_round078_frozen_identities(self):
        for relative, expected in PREVIOUS078.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        if subject.WITNESS.exists():
            raw = subject.WITNESS.read_bytes()
            self.assertEqual(len(raw), 31376)
            self.assertEqual(sha(raw), EXPECTED_WITNESS)
            self.assertEqual(json.loads(raw)["status"], "PASS")
        else:
            self.assertFalse(subject.WITNESS.exists())

    def test_12_registry_and_empty_round080_boundary(self):
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        claims = registry["claims"]
        ids = [row["id"] for row in claims]
        if registry["snapshot"]["through_round"] == 78:
            self.assertEqual(registry["snapshot"]["claim_count"], 197)
            self.assertEqual(len(claims), 197)
            self.assertNotIn("B01-T198", ids)
            self.assertNotIn("B01-T199", ids)
        else:
            self.assertEqual(registry["snapshot"]["through_round"], 120)
            self.assertEqual(registry["snapshot"]["claim_count"], 281)
            self.assertEqual(registry["snapshot"]["round120_direct_predecessor_round"], 119)
            self.assertEqual(ids, [f"B01-T{index:03d}" for index in range(1, 282)])
            for claim_id in ("B01-T198", "B01-T199"):
                row = claims[ids.index(claim_id)]
                self.assertEqual(row["id"], claim_id)
                self.assertEqual(row["witnesses"][0]["sha256"], EXPECTED_WITNESS)
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
        next_paths = [
            path for base in ("src", "测试", "文档", "思维过程", "见证")
            for path in (ROOT / base).rglob("*")
            if path.is_file() and ("081" in path.name or "round081" in path.name)
        ]
        self.assertEqual(next_paths, [])
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha((ROOT / "README.md").read_bytes()),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")


if __name__ == "__main__":
    unittest.main()
