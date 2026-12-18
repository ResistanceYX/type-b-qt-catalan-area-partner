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

from typeb.transport import branch01_composition_visibility as subject

ROOT = Path(__file__).resolve().parents[1]
WORK = Path("/mnt/agents/work")
INDEPENDENT_PATH = ROOT / "测试/只读分支01第078轮模型复合可见性验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的模型复合与可见性输运.md"
RECORD = ROOT / "思维过程/分支01/第078轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_WITNESS = "65387189390cd08e6346a4fd262a593f8dd9bd58920eb18e5febf6d83cc98aae"
EXPECTED_ROWS = "9e29e1a26f3f96b556ea1690ed349693b9fe1ebe1cb777e5b61e15a5c4f051fb"
PREVIOUS077 = {
    "src/typeb/transport/branch01_nonsummable_validity.py": "1956ccf7cc9bf1e02b10b3964358e2d4534ef5d34747e332a95825c484d25c99",
    "测试/只读分支01第077轮非可和有效边界验证.py": "f5d940b1868b034025ab643a182de77c2994114f46d4865d383d0dcbd45436b6",
    "文档/分支01/定理/横超射线值的非可和有效边界.md": "b28f319e7df2805abf18fd532e09fcc111e1a549ea8ce14b33583830122b5b73",
    "思维过程/分支01/第077轮-2026-12-14.md": "43868a464289b7ac82d63e5bee852f10095bf2a49e55183beca1fa89fd89fd83",
    "见证/运输/branch01-nonsummable-validity.json": "46ae9068cabd8e5aa55f331ead374f21d27a001cff8f75125c9987c5f8d931a3",
}
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": str(ROOT / "src")}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_independent():
    spec = importlib.util.spec_from_file_location("round078_test_independent", INDEPENDENT_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class CompositionVisibilityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.dont_write_bytecode = True
        cls.audit = subject.build_audit()
        cls.census = cls.audit["finite_composition_census"]
        cls.sync = cls.audit["synchronization"]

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
            "schema": subject.INPUT_SCHEMA, "level": "3/2", "components": [
                {"prefix_weights": ["1/2", "2"], "active_prefix": [1, 0]},
                {"prefix_weights": ["1", "1/4"], "active_prefix": [1, 1]},
            ],
        }

    def test_01_theorem_and_research_boundaries(self):
        theorem = THEOREM.read_text(encoding="utf-8")
        record = RECORD.read_text(encoding="utf-8")
        for token in (
            "B01-T196", "B01-T197", "共同时间", "d_t(R)=\\sum_\\alpha",
            "k_n=n+\\lceil nc_n\\rceil", "2^{r_n}-1-r_n", "F(T_n)", "独立时间序列",
            "固定时刻最优解", "正权激活支撑", "第079轮", "有限目标审计",
        ):
            self.assertIn(token, theorem)
        self.assertIn("不是独立时间序列下可见集的无条件积公式", theorem)
        self.assertIn("时间相对一致性仍然成立", theorem)
        self.assertIn("值相对一致性失败", theorem)
        self.assertIn("开始分支01第078轮", record)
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

    def test_03_exact_composition_and_external_sample(self):
        result = subject.analyze_target(self.sample())
        self.assertEqual(result["component_costs"], ["1/2", "5/4"])
        self.assertEqual(result["prefix"]["threshold_lower"], "7/4")
        certificate = result["synchronized_certificate"]
        self.assertEqual(certificate["component_count"], 2)
        self.assertEqual(certificate["time_exponent"], 6)
        self.assertEqual(certificate["time"], "64")
        self.assertEqual(certificate["base_cost"], "441/32")
        self.assertEqual(certificate["direction_cost"], "1/32")
        self.assertEqual(certificate["optimal_ray"], "449/32")
        self.assertEqual(certificate["gap"], "7/4")
        self.assertEqual(certificate["time_relative_ratio"], "7/256")
        self.assertEqual(certificate["value_relative_ratio"], "56/449")
        self.assertEqual(result["visibility"]["absolute_level"], "nonmember")
        self.assertEqual(result["visibility"]["exact_sequence"], "no")
        zero = self.sample()
        zero["components"][0]["active_prefix"] = [0, 0]
        zero["components"][1]["active_prefix"] = [0, 0]
        answer = subject.analyze_target(zero)
        self.assertEqual(answer["prefix"]["threshold_lower"], "0")
        self.assertTrue(answer["synchronized_certificate"]["exact_optimal"])
        self.assertEqual(answer["visibility"]["exact_sequence"], "undetermined")

    def test_04_input_validation_on_both_ends(self):
        independent = load_independent()
        valid_zero = self.sample()
        valid_zero["components"][0]["prefix_weights"][0] = "0"
        self.assertEqual(subject.analyze_target(valid_zero)["component_costs"][0], "0")
        self.assertEqual(independent.evaluate(valid_zero)["component_costs"][0], "0")
        invalid = []
        invalid.append(dict(self.sample(), schema="wrong"))
        invalid.append(dict(self.sample(), unknown=0))
        invalid.append(dict(self.sample(), components=[]))
        invalid.append(dict(self.sample(), level="-1"))
        for component_index, weight_index, value in ((0, 0, 0.5), (0, 0, True), (0, 0, "-1")):
            view = self.sample()
            view["components"][component_index]["prefix_weights"][weight_index] = value
            invalid.append(view)
        view = self.sample()
        view["components"][0]["active_prefix"][0] = True
        invalid.append(view)
        view = self.sample()
        view["components"][0]["active_prefix"] = [1]
        invalid.append(view)
        view = self.sample()
        view["components"][1]["prefix_weights"] = ["1"]
        view["components"][1]["active_prefix"] = [1]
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

    def test_05_finite_composition_census(self):
        expected = {
            "family_pair_count": 25, "view_count": 2125, "component_count": 4250,
            "prefix_formula_check_count": 4250, "component_gap_identity_check_count": 4250,
            "composite_gap_identity_check_count": 2125, "relative_bound_check_count": 4200,
            "permutation_invariance_check_count": 2125, "level_query_count": 8500,
            "level_soundness_check_count": 8500, "level_member": 0,
            "level_nonmember": 7450, "level_undetermined": 1050,
            "exact_visibility_yes": 0, "exact_visibility_no": 2025,
            "exact_visibility_undetermined": 100, "exact_optimal_certificate_count": 100,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.census[key], value, key)
        self.assertEqual(self.census["all_rows_sha256"], EXPECTED_ROWS)
        self.assertEqual(len(self.census["per_family_pairs"]), 25)
        self.assertTrue(all(row["counts"]["view_count"] == 85 for row in self.census["per_family_pairs"]))

    def test_06_abstract_laws_and_external_examples(self):
        laws = self.audit["abstract_composition_laws"]
        self.assertEqual(laws["gap_at_common_time"], "sum of component gaps")
        self.assertEqual(laws["fixed_time_exact_optima"], "cartesian product when finite")
        self.assertFalse(laws["visible_sets_are_unconditionally_product_for_independent_times"])
        examples = self.audit["external_examples"]
        self.assertEqual(len(examples), 4)
        self.assertEqual(examples[0]["prefix"]["length"], 0)
        self.assertEqual(examples[0]["synchronized_certificate"]["gap"], "0")
        self.assertEqual(examples[1]["prefix"]["threshold_lower"], "7/4")
        self.assertEqual(examples[2]["prefix"]["component_count"], 3)
        self.assertEqual(examples[2]["prefix"]["threshold_lower"], "5/4")
        self.assertEqual(examples[3]["prefix"]["threshold_lower"], "0")
        self.assertTrue(examples[3]["synchronized_certificate"]["exact_optimal"])
        self.assertEqual(examples[3]["visibility"]["exact_sequence"], "undetermined")

    def test_07_desynchronization_failure_and_common_cutoff_repair(self):
        sync = self.sync
        self.assertEqual(sync["sample_count"], 5)
        self.assertEqual(sync["stale_gap_identity_check_count"], 10)
        self.assertEqual(sync["stale_time_bound_preserved_count"], 5)
        self.assertEqual(sync["stale_value_one_over_n_failure_count"], 5)
        self.assertEqual(sync["repaired_relative_bound_check_count"], 10)
        self.assertEqual(sync["stale_time_limit"], "0")
        self.assertEqual(sync["stale_value_limit"], "infinity")
        row = sync["rows"][1]
        self.assertEqual(row["length"], 2)
        self.assertEqual(row["second_cost"], "20")
        self.assertEqual(row["first_independent_cutoff"], 2)
        self.assertEqual(row["second_independent_cutoff"], 42)
        self.assertEqual(row["shift"], 40)
        self.assertEqual(Fraction(row["first_stale"]["gap"]), 2 ** 40 - 41 + Fraction(1, 4) - Fraction(1, 2 ** 42))
        self.assertLessEqual(Fraction(row["stale_time_relative_ratio"]), Fraction(1, 2))
        self.assertGreater(Fraction(row["stale_value_relative_ratio"]), Fraction(1, 2))
        repaired = row["repaired_certificate"]
        self.assertEqual(repaired["time_exponent"], 42)
        self.assertEqual(repaired["gap"], "20")
        self.assertLessEqual(Fraction(repaired["time_relative_ratio"]), Fraction(1, 2))
        self.assertLessEqual(Fraction(repaired["value_relative_ratio"]), Fraction(1, 4))

    def test_08_synchronized_threshold_and_visibility_boundaries(self):
        construction = self.audit["synchronized_construction"]
        self.assertEqual(construction["gap"], "c_n")
        self.assertEqual(construction["time_relative_bound"], "1/n")
        self.assertEqual(construction["value_relative_bound"], "1/(p*n)")
        self.assertEqual(construction["extended_threshold"], "sum of component thresholds")
        self.assertFalse(self.audit["certificate_assumptions"]["independent_visibility_sequences_automatically_synchronize"])
        self.assertFalse(self.audit["certificate_assumptions"]["finite_prefix_validates_tail_claim"])
        for family in subject.FAMILY_NAMES:
            for length in range(4):
                view = subject.make_view(family, family, length, 0, 0)
                result = subject.analyze_target(view)
                self.assertEqual(result["synchronized_certificate"]["gap"], "0")
                self.assertEqual(result["visibility"]["absolute_level"], "undetermined")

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
        with tempfile.TemporaryDirectory(prefix="round078-test-") as folder:
            path = Path(folder) / "input.json"
            path.write_bytes(raw)
            outputs = [
                self.run_cli(Path(subject.__file__), "--analyze", path),
                self.run_cli(INDEPENDENT_PATH, "--analyze", path),
                self.run_cli(Path(subject.__file__), "--analyze", "-", raw=raw),
                self.run_cli(INDEPENDENT_PATH, "--analyze", "-", raw=raw),
            ]
        self.assertEqual(len(set(outputs)), 1)
        self.assertEqual(json.loads(outputs[0])["prefix"]["threshold_lower"], "7/4")

    def test_11_unique_witness_and_round077_frozen_identities(self):
        for relative, expected in PREVIOUS077.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        if subject.WITNESS.exists():
            raw = subject.WITNESS.read_bytes()
            self.assertEqual(len(raw), 102644)
            self.assertEqual(sha(raw), EXPECTED_WITNESS)
            self.assertEqual(json.loads(raw)["status"], "PASS")
        else:
            self.assertFalse(subject.WITNESS.exists())

    def test_12_registry_and_empty_round079_boundary(self):
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        claims = registry["claims"]
        ids = [row["id"] for row in claims]
        if registry["snapshot"]["through_round"] == 77:
            self.assertEqual(registry["snapshot"]["claim_count"], 195)
            self.assertEqual(len(claims), 195)
            self.assertNotIn("B01-T196", ids)
            self.assertNotIn("B01-T197", ids)
        else:
            self.assertEqual(registry["snapshot"]["through_round"], 120)
            self.assertEqual(registry["snapshot"]["claim_count"], 281)
            self.assertEqual(registry["snapshot"]["round120_direct_predecessor_round"], 119)
            self.assertEqual(ids, [f"B01-T{index:03d}" for index in range(1, 282)])
            for claim_id in ("B01-T196", "B01-T197"):
                row = claims[ids.index(claim_id)]
                self.assertEqual(row["id"], claim_id)
                self.assertEqual(row["witnesses"][0]["sha256"], EXPECTED_WITNESS)
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
        next_paths = [
            path for base in ("src", "测试", "文档", "思维过程", "见证")
            for path in (ROOT / base).rglob("*")
            if path.is_file() and ("080" in path.name or "round080" in path.name)
        ]
        self.assertEqual(next_paths, [])
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha((ROOT / "README.md").read_bytes()), "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")


if __name__ == "__main__":
    unittest.main()
