"""Focused pre/post-witness tests for branch 01 round 075."""
import ast
import hashlib
import importlib.util
import inspect
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MAIN_PATH = ROOT / "src/typeb/transport/branch01_finite_coordinate_sequence.py"
INDEPENDENT_PATH = ROOT / "测试/只读分支01第075轮有限坐标序列可见性验证.py"
WITNESS = ROOT / "见证/运输/branch01-finite-coordinate-sequence.json"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的有限坐标序列可见性.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
main = load_module("branch01_round075_main", MAIN_PATH)
independent = load_module("branch01_round075_independent", INDEPENDENT_PATH)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_json(path, *args, stdin=None):
    completed = subprocess.run(
        [sys.executable, str(path), *map(str, args)], cwd=ROOT, input=stdin,
        capture_output=True, check=True,
        env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    return json.loads(completed.stdout)


class Round075FiniteCoordinateSequence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = main.build_audit()
        cls.independent_result = independent.build_audit()

    def test_01_general_theorem_and_boundaries(self):
        self.assertEqual(self.result["claims"], ["B01-T190", "B01-T191"])
        law = self.result["general_sequence_law"]
        self.assertEqual(law["B01-T190"]["exact_sequence_locus_on_target"], "{x:tau(x)=0}")
        self.assertTrue(law["B01-T190"]["finite_generators_do_not_imply_finite_state_space"])
        self.assertTrue(law["B01-T190"]["nets_are_not_needed_for_these_target_visible_points"])
        self.assertEqual(law["B01-T191"]["sharp_classification"],
                         "exactly the clopen subsets of K, including empty and whole")
        self.assertFalse(law["B01-T191"]["non_clopen_exact_locus_realizable_by_finite_generators"])
        self.assertFalse(law["B01-T191"]["arbitrary_infinite_or_non_summable_input_classified_here"])
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T190", "B01-T191", "有限生成元不等于有限状态空间",
                      "连续统基数", "共尾子网", "d_{2^k}(S_k(x))=\\tau(x)",
                      "恰为全部 clopen 子集", "零权生成元不改变成本或可见轨迹",
                      "不替代", "19713", "77793", "466758", "22"):
            self.assertIn(token, text)
        self.assertNotIn("有限生成元模型化为第071轮的有限离散横超空间，并以", text)

    def test_02_source_and_file_access_boundaries(self):
        source = MAIN_PATH.read_text(encoding="utf-8")
        independent_source = INDEPENDENT_PATH.read_text(encoding="utf-8")
        ast.parse(source)
        tree = ast.parse(independent_source)
        self.assertEqual(source.count('.open("xb")'), 1)
        self.assertNotIn("write_witness", independent_source)
        self.assertNotIn("--write-witness", independent_source)
        self.assertNotIn("--force", source)
        self.assertNotIn("--force", independent_source)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                self.assertTrue(all(not alias.name.startswith("typeb") for alias in node.names))
            if isinstance(node, ast.ImportFrom):
                self.assertFalse((node.module or "").startswith("typeb"))
        for module in (main, independent):
            construction = inspect.getsource(module.build_audit)
            self.assertNotIn("read_bytes", construction)
            self.assertNotIn("read_text", construction)
            self.assertNotIn("open(", construction)
            self.assertFalse(module.build_audit()["solver_used"])
            self.assertFalse(module.build_audit()["construction_reads_saved_target"])

    def test_03_external_examples_and_zero_weight_refinement(self):
        examples = self.result["finite_external_examples"]["examples"]
        self.assertEqual(len(examples), 5)
        half, overlapping, all_zero, no_zero, empty = examples
        self.assertEqual(half["statistics"]["feasible_atom_count"], 4)
        self.assertEqual(half["statistics"]["exact_visible_atom_count"], 2)
        self.assertEqual(half["visibility"]["positive_complement_cover"], ["right_half"])
        self.assertEqual(overlapping["maximum_threshold"], "5/2")
        self.assertEqual(overlapping["statistics"]["feasible_atom_count"], 6)
        self.assertEqual(overlapping["statistics"]["exact_visible_atom_count"], 2)
        self.assertTrue(all_zero["visibility"]["exact_locus_is_whole_space"])
        self.assertTrue(no_zero["visibility"]["exact_locus_is_empty"])
        self.assertTrue(empty["visibility"]["exact_locus_is_whole_space"])
        for result in examples:
            for atom in result["atoms"]:
                self.assertEqual(atom["exact_sequence_visible"],
                                 main.Fraction(atom["threshold"]) == 0)
                self.assertTrue(atom["time_relative_sequence_visible"])
                self.assertTrue(atom["value_relative_sequence_visible"])

    def test_04_exact_sequence_identities_and_input_rejections(self):
        for module in (main, independent):
            threshold = module.Fraction(1, 2)
            total = module.Fraction(5, 2)
            for cutoff in (1, 2, 4):
                row = module.sequence_certificate(threshold, total, cutoff)
                self.assertEqual(row["gap"], "1/2")
                self.assertFalse(row["exact_optimal"])
                self.assertEqual(module.Fraction(row["time_relative_ratio"]),
                                 threshold / 2 ** cutoff)
                self.assertEqual(module.Fraction(row["value_relative_ratio"]),
                                 threshold / (cutoff + 1 + module.Fraction(1, 2 ** cutoff)))
            zero = module.sequence_certificate(module.Fraction(0), total, 4)
            self.assertTrue(zero["exact_optimal"])
            self.assertEqual(zero["gap"], "0")
            valid = {"schema": module.INPUT_SCHEMA, "generators": [
                {"name": "g", "fixed": {"3": 1}, "weight": "2/7"}]}
            report = module.analyze_input_bytes(module.canonical_bytes(valid))
            self.assertEqual(report["status"], "PASS")
            self.assertEqual(report["result"]["maximum_threshold"], "2/7")
            bad_values = [
                {"schema": "wrong", "generators": []},
                {"schema": module.INPUT_SCHEMA, "generators": {}},
                {"schema": module.INPUT_SCHEMA, "generators": [], "extra": 1},
                {"schema": module.INPUT_SCHEMA, "generators": [
                    {"name": "g", "fixed": {}, "weight": "-1"}]},
                {"schema": module.INPUT_SCHEMA, "generators": [
                    {"name": "g", "fixed": {}, "weight": 0.5}]},
                {"schema": module.INPUT_SCHEMA, "generators": [
                    {"name": "g", "fixed": {}, "weight": "0"},
                    {"name": "g", "fixed": {}, "weight": "1"}]},
                {"schema": module.INPUT_SCHEMA, "generators": [
                    {"name": "g", "fixed": {"01": 0}, "weight": "0"}]},
                {"schema": module.INPUT_SCHEMA, "generators": [
                    {"name": "g", "fixed": {"0": True}, "weight": "0"}]},
                {"schema": module.INPUT_SCHEMA, "generators": [
                    {"name": "g", "fixed": {"0": 2}, "weight": "0"}]},
                {"schema": module.INPUT_SCHEMA, "generators": [
                    {"name": "", "fixed": {}, "weight": "0"}]},
            ]
            for bad in bad_values:
                with self.assertRaises((AssertionError, ValueError)):
                    module.analyze_target(bad)
            with self.assertRaises(ValueError):
                module.analyze_input_bytes(b"not json")

    def test_05_separate_finite_coordinate_census(self):
        census = self.result["finite_coordinate_census"]
        expected = {
            "family_count": 19713, "generator_count": 118154,
            "positive_generator_count": 59077, "finite_prefix_assignment_count": 78681,
            "feasible_atom_count": 77793, "exact_visible_atom_count": 15130,
            "exact_visible_assignment_count": 15530,
            "threshold_identity_check_count": 236043,
            "zero_locus_cover_check_count": 78681,
            "sequence_certificate_count": 233379,
            "exact_optimal_certificate_count": 45390,
            "relative_bound_check_count": 466758,
            "families_with_empty_exact_locus": 10799,
            "families_with_whole_exact_locus": 522, "violation_count": 0,
        }
        for name, value in expected.items():
            self.assertEqual(census[name], value, name)
        self.assertTrue(self.result["finite_coordinate_census_is_separate"])
        self.assertTrue(census["infinite_product_is_not_a_finite_state_space"])
        self.assertFalse(census["finite_enumeration_replaces_general_proof"])
        self.assertEqual([row["family_count"] for row in census["per_size"]], [3, 27, 19683])
        self.assertEqual([row["finite_prefix_assignment_count"] for row in census["per_size"]],
                         [3, 51, 78627])
        self.assertEqual([row["rows_sha256"] for row in census["per_size"]], [
            "deeab6837495088917c8a4f708dfc56a155728791fda8004f6821c97ca6ed525",
            "61a4e214b39d4d61bd65a72e4693b0d49e3d2150dc56e6c92031c915b6a5a2cf",
            "ba5a0216ef05210b31fae6e0db9bae28ee8c1a1fe6d4a6749c76f849abe68509",
        ])

    def test_06_separate_finite_exact_locus_census(self):
        census = self.result["finite_exact_locus_census"]
        self.assertEqual(census["target_count"], 22)
        self.assertEqual(census["cover_generator_count"], 37)
        self.assertEqual(census["exact_locus_roundtrip_check_count"], 74)
        self.assertEqual(census["empty_locus_target_count"], 3)
        self.assertEqual(census["whole_locus_target_count"], 3)
        self.assertEqual(census["violation_count"], 0)
        self.assertTrue(self.result["finite_exact_locus_census_is_separate"])
        self.assertFalse(census["finite_cube_census_replaces_general_proof"])
        self.assertEqual([row["target_count"] for row in census["per_size"]], [2, 4, 16])
        self.assertEqual([row["rows_sha256"] for row in census["per_size"]], [
            "8944f8bf7ff7b6567eaa7efc20c0deca3bc09b2231282e88981282a02788affa",
            "42e3b9aba4b1a2a50b5e4447ca0bb7937c09b5be1dd0ed3fe3e5ba793139a8b8",
            "cbfcd827948fab51d8122ffe95c0cf488dfa67e760bbdd79884065578c9c087e",
        ])
        for module in (main, independent):
            for size in (0, 1, 2):
                full = (1 << (2 ** size)) - 1
                for mask in (0, full):
                    result = module.analyze_target(module.complement_cover_family(size, mask))
                    self.assertEqual(result["visibility"]["exact_locus_is_empty"], mask == 0)
                    self.assertEqual(result["visibility"]["exact_locus_is_whole_space"], mask == full)

    def test_07_infinite_zero_locus_and_representation_boundary(self):
        positive = {"schema": main.INPUT_SCHEMA, "generators": [
            {"name": "right", "fixed": {"0": 1}, "weight": "1"}]}
        with_zero = {"schema": main.INPUT_SCHEMA, "generators": positive["generators"] + [
            {"name": "zero", "fixed": {"1": 1}, "weight": "0"}]}
        for module in (main, independent):
            plain_result = module.analyze_target(positive)
            refined_result = module.analyze_target(with_zero)
            self.assertEqual(plain_result["statistics"]["feasible_atom_count"], 2)
            self.assertEqual(refined_result["statistics"]["feasible_atom_count"], 4)
            self.assertEqual(plain_result["maximum_threshold"], refined_result["maximum_threshold"])
            self.assertEqual(plain_result["statistics"]["exact_visible_atom_count"], 1)
            self.assertEqual(refined_result["statistics"]["exact_visible_atom_count"], 2)
            self.assertEqual(plain_result["visibility"]["positive_complement_cover"],
                             refined_result["visibility"]["positive_complement_cover"])
            self.assertIn("infinite binary product", plain_result["generated_model"]["state_space"])

    def test_08_independent_payload_is_byte_identical(self):
        self.assertEqual(main.canonical_bytes(self.result),
                         independent.canonical_bytes(self.independent_result))
        self.assertEqual(main.audit_payload(self.result),
                         independent.audit_payload(self.independent_result))
        for name in ("normalize_family", "assignment_rows", "membership_mask",
                     "finite_coordinate_census", "finite_exact_locus_census"):
            self.assertNotEqual(inspect.getsource(getattr(main, name)),
                                inspect.getsource(getattr(independent, name)), name)

    def test_09_cli_file_and_standard_input_external_analysis(self):
        expected = main.audit_payload(self.result)
        self.assertEqual(run_json(MAIN_PATH), expected)
        self.assertEqual(run_json(INDEPENDENT_PATH), expected)
        target = {"schema": main.INPUT_SCHEMA, "generators": [
            {"name": "left", "fixed": {"0": 0}, "weight": "1/2"},
            {"name": "nested", "fixed": {"0": 0, "1": 1}, "weight": "2"},
            {"name": "free_zero", "fixed": {"2": 1}, "weight": "0"}]}
        raw = main.canonical_bytes(target)
        with tempfile.TemporaryDirectory(prefix="branch01-round075-") as folder:
            external = Path(folder) / "target.json"
            external.write_bytes(raw)
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                file_report = run_json(endpoint, "--analyze", external)
                stdin_report = run_json(endpoint, "--analyze", "-", stdin=raw)
                self.assertEqual(file_report, stdin_report)
                self.assertEqual(file_report["result"]["maximum_threshold"], "5/2")
                self.assertEqual(file_report["result"]["statistics"]["feasible_atom_count"], 6)
        if WITNESS.exists():
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                verified = run_json(endpoint, "--verify")
                replayed = run_json(endpoint, "--replay-read-only", WITNESS)
                self.assertEqual(verified["status"], "PASS")
                self.assertEqual(replayed["witness_sha256"], verified["witness_sha256"])

    def test_10_unique_witness_and_frozen_bytes(self):
        if not WITNESS.exists():
            self.skipTest("round-075 witness has not been created")
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, main.canonical_bytes(self.result))
        self.assertEqual(raw, independent.canonical_bytes(self.independent_result))
        self.assertEqual(main.read_witness(WITNESS), self.result)
        self.assertEqual(independent.read_witness(WITNESS), self.result)
        self.assertEqual(sha256(WITNESS), main.canonical_sha256(self.result))
        witnesses = list(ROOT.glob("见证/运输/*finite-coordinate-sequence*"))
        self.assertEqual(witnesses, [WITNESS])

    def test_11_previous_frozen_objects_and_round_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_hierarchy_germ_inverse.py":
                "86b6319c9791bb16c52939b3325ff21fe5584bd60a55878cd3dbc7d84884eef4",
            "测试/只读分支01第074轮层级左胚逆实现验证.py":
                "15081637ed0bde0234a2058ac7156c47cf7d5a8b6ffa430da06967aad2de703d",
            "文档/分支01/定理/横超射线值的层级族与左胚逆实现.md":
                "f396c8d7d95f386071efe1168a138f39e6ddcbb39a36f96e80a28ceed8030763",
            "思维过程/分支01/第074轮-2026-12-14.md":
                "1a956b3933b4b60937e5605fdf89ac90f34d100e7e167e6f16b18e56028ead53",
            "见证/运输/branch01-hierarchy-germ-inverse.json":
                "42ea0c37092a2e63210c42961db0e74b171883eb2d155a3f9e874ce228c5a5ea",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for name, expected in frozen.items():
            self.assertEqual(sha256(ROOT / name), expected, name)
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse([p for p in ROOT.rglob("*") if "077" in p.name])
        self.assertFalse(list(ROOT.rglob("*.pyc")))
        self.assertFalse([p for p in ROOT.rglob("*") if p.name == "__pycache__"])

    def test_12_cumulative_claim_registry(self):
        text = REGISTRY.read_text(encoding="utf-8")
        through = int(re.search(r"(?m)^  through_round: (\d+)$", text).group(1))
        count = int(re.search(r"(?m)^  claim_count: (\d+)$", text).group(1))
        claims = re.findall(r"(?m)^  - id: (B01-T\d+)$", text)
        self.assertEqual(claims[:189], [f"B01-T{i:03d}" for i in range(1, 190)])
        if through == 74:
            self.assertEqual(count, 189)
            self.assertEqual(len(claims), 189)
        elif through == 75:
            self.assertEqual(count, 191)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 192)])
            self.assertIn("round075_direct_predecessor_round: 74", text)
            self.assertIn("path: 见证/运输/branch01-finite-coordinate-sequence.json", text)
            self.assertTrue(WITNESS.exists())
            self.assertIn(f"sha256: {sha256(WITNESS)}", text)
        elif through == 76:
            self.assertEqual(count, 193)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 194)])
            self.assertIn("round076_direct_predecessor_round: 75", text)
            self.assertIn("path: 见证/运输/branch01-summable-tail-modulus.json", text)
            current_witness = ROOT / "见证/运输/branch01-summable-tail-modulus.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 77:
            self.assertEqual(count, 195)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 196)])
            self.assertIn("round077_direct_predecessor_round: 76", text)
            self.assertIn("path: 见证/运输/branch01-nonsummable-validity.json", text)
            current_witness = ROOT / "见证/运输/branch01-nonsummable-validity.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 78:
            self.assertEqual(count, 197)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 198)])
            self.assertIn("round078_direct_predecessor_round: 77", text)
            self.assertIn("path: 见证/运输/branch01-composition-visibility.json", text)
            current_witness = ROOT / "见证/运输/branch01-composition-visibility.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 79:
            self.assertEqual(count, 199)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 200)])
            self.assertIn("round079_direct_predecessor_round: 78", text)
            self.assertIn("path: 见证/运输/branch01-path-cover-visibility.json", text)
            current_witness = ROOT / "见证/运输/branch01-path-cover-visibility.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 80:
            self.assertEqual(count, 201)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 202)])
            self.assertIn("round080_direct_predecessor_round: 79", text)
            self.assertIn("path: 见证/运输/branch01-unified-observation-gateway.json", text)
            current_witness = ROOT / "见证/运输/branch01-unified-observation-gateway.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 81:
            self.assertEqual(count, 203)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 204)])
            self.assertIn("round081_direct_predecessor_round: 80", text)
            self.assertIn("path: 见证/运输/branch01-finite-sharp-decision.json", text)
            current_witness = ROOT / "见证/运输/branch01-finite-sharp-decision.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 82:
            self.assertEqual(count, 205)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 206)])
            self.assertIn("round082_direct_predecessor_round: 81", text)
            self.assertIn("path: 见证/运输/branch01-certificate-composition.json", text)
            current_witness = ROOT / "见证/运输/branch01-certificate-composition.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 83:
            self.assertEqual(count, 207)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 208)])
            self.assertIn("round083_direct_predecessor_round: 82", text)
            self.assertIn("path: 见证/运输/branch01-incremental-refinement.json", text)
            current_witness = ROOT / "见证/运输/branch01-incremental-refinement.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 84:
            self.assertEqual(count, 209)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 210)])
            self.assertIn("round084_direct_predecessor_round: 83", text)
            self.assertIn("path: 见证/运输/branch01-finite-composite-transport.json", text)
            current_witness = ROOT / "见证/运输/branch01-finite-composite-transport.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 85:
            self.assertEqual(count, 211)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 212)])
            self.assertIn("round085_direct_predecessor_round: 84", text)
            self.assertIn("path: 见证/运输/branch01-stale-cutoff-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-stale-cutoff-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 86:
            self.assertEqual(count, 213)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 214)])
            self.assertIn("round086_direct_predecessor_round: 85", text)
            self.assertIn("path: 见证/运输/branch01-algebraic-tail-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-algebraic-tail-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 87:
            self.assertEqual(count, 215)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 216)])
            self.assertIn("round087_direct_predecessor_round: 86", text)
            self.assertIn("path: 见证/运输/branch01-general-algebraic-tail.json", text)
            current_witness = ROOT / "见证/运输/branch01-general-algebraic-tail.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 88:
            self.assertEqual(count, 217)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 218)])
            self.assertIn("round088_direct_predecessor_round: 87", text)
            self.assertIn("path: 见证/运输/branch01-heterogeneous-algebraic-tail.json", text)
            current_witness = ROOT / "见证/运输/branch01-heterogeneous-algebraic-tail.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 89:
            self.assertEqual(count, 219)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 220)])
            self.assertIn("round089_direct_predecessor_round: 88", text)
            self.assertIn("path: 见证/运输/branch01-common-time-recovery-modulus.json", text)
            current_witness = ROOT / "见证/运输/branch01-common-time-recovery-modulus.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 90:
            self.assertEqual(count, 221)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 222)])
            self.assertIn("round090_direct_predecessor_round: 89", text)
            self.assertIn("path: 见证/运输/branch01-joint-recovery-patterns.json", text)
            current_witness = ROOT / "见证/运输/branch01-joint-recovery-patterns.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 91:
            self.assertEqual(count, 223)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 224)])
            self.assertIn("round091_direct_predecessor_round: 90", text)
            self.assertIn("path: 见证/运输/branch01-certified-recovery-observation.json", text)
            current_witness = ROOT / "见证/运输/branch01-certified-recovery-observation.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 92:
            self.assertEqual(count, 225)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 226)])
            self.assertIn("round092_direct_predecessor_round: 91", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-phases.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-phases.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 93:
            self.assertEqual(count, 227)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 228)])
            self.assertIn("round093_direct_predecessor_round: 92", text)
            self.assertIn("path: 见证/运输/branch01-exact-recovery-limsup-triples.json", text)
            current_witness = ROOT / "见证/运输/branch01-exact-recovery-limsup-triples.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 94:
            self.assertEqual(count, 229)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 230)])
            self.assertIn("round094_direct_predecessor_round: 93", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-value-projections.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-value-projections.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 95:
            self.assertEqual(count, 231)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 232)])
            self.assertIn("round095_direct_predecessor_round: 94", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-joint-regions.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-joint-regions.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 96:
            self.assertEqual(count, 233)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 234)])
            self.assertIn("round096_direct_predecessor_round: 95", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-interval-regions.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-interval-regions.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 97:
            self.assertEqual(count, 235)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 236)])
            self.assertIn("round097_direct_predecessor_round: 96", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-interval-projections.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-interval-projections.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 98:
            self.assertEqual(count, 237)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 238)])
            self.assertIn("round098_direct_predecessor_round: 97", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-interval-pair-projections.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-interval-pair-projections.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 99:
            self.assertEqual(count, 239)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 240)])
            self.assertIn("round099_direct_predecessor_round: 98", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-realization-fibers.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-realization-fibers.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 100:
            self.assertEqual(count, 241)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 242)])
            self.assertIn("round100_direct_predecessor_round: 99", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-envelope.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-envelope.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 101:
            self.assertEqual(count, 243)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 244)])
            self.assertIn("round101_direct_predecessor_round: 100", text)
            self.assertIn("path: 见证/运输/branch01-local-value-shifted-time.json", text)
            current_witness = ROOT / "见证/运输/branch01-local-value-shifted-time.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 102:
            self.assertEqual(count, 245)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 246)])
            self.assertIn("round102_direct_predecessor_round: 101", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-synchronization.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-synchronization.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 103:
            self.assertEqual(count, 247)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 248)])
            self.assertIn("round103_direct_predecessor_round: 102", text)
            self.assertIn("path: 见证/运输/branch01-real-order-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-real-order-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 104:
            self.assertEqual(count, 249)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 250)])
            self.assertIn("round104_direct_predecessor_round: 103", text)
            self.assertIn("path: 见证/运输/branch01-mixed-real-order-classification.json", text)
            current_witness = ROOT / "见证/运输/branch01-mixed-real-order-classification.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 105:
            self.assertEqual(count, 251)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 252)])
            self.assertIn("round105_direct_predecessor_round: 104", text)
            self.assertIn("path: 见证/运输/branch01-log-algebraic-tail-foundation.json", text)
            current_witness = ROOT / "见证/运输/branch01-log-algebraic-tail-foundation.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 106:
            self.assertEqual(count, 253)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 254)])
            self.assertIn("round106_direct_predecessor_round: 105", text)
            self.assertIn("path: 见证/运输/branch01-log-tail-recovery-uniqueness.json", text)
            current_witness = ROOT / "见证/运输/branch01-log-tail-recovery-uniqueness.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 107:
            self.assertEqual(count, 255)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 256)])
            self.assertIn("round107_direct_predecessor_round: 106", text)
            self.assertIn("path: 见证/运输/branch01-iterated-log-tail-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-iterated-log-tail-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 108:
            self.assertEqual(count, 257)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 258)])
            self.assertIn("round108_direct_predecessor_round: 107", text)
            self.assertIn("path: 见证/运输/branch01-finite-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-finite-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 109:
            self.assertEqual(count, 259)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 260)])
            self.assertIn("round109_direct_predecessor_round: 108", text)
            self.assertIn("path: 见证/运输/branch01-weighted-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-weighted-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 110:
            self.assertEqual(count, 261)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 262)])
            self.assertIn("round110_direct_predecessor_round: 109", text)
            self.assertIn("path: 见证/运输/branch01-critical-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-critical-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 111:
            self.assertEqual(count, 263)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 264)])
            self.assertIn("round111_direct_predecessor_round: 110", text)
            self.assertIn("path: 见证/运输/branch01-signed-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-signed-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 112:
            self.assertEqual(count, 265)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 266)])
            self.assertIn("round112_direct_predecessor_round: 111", text)
            self.assertIn("path: 见证/运输/branch01-nonnegative-signed-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-nonnegative-signed-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 113:
            self.assertEqual(count, 267)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 268)])
            self.assertIn("round113_direct_predecessor_round: 112", text)
            self.assertIn("path: 见证/运输/branch01-zero-order-initial-factor-correction.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-order-initial-factor-correction.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 114:
            self.assertEqual(count, 269)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 270)])
            self.assertIn("round114_direct_predecessor_round: 113", text)
            self.assertIn("path: 见证/运输/branch01-all-real-order-terminal-growth.json", text)
            current_witness = ROOT / "见证/运输/branch01-all-real-order-terminal-growth.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 115:
            self.assertEqual(count, 271)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 272)])
            self.assertIn("round115_direct_predecessor_round: 114", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-scalarization.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-scalarization.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 116:
            self.assertEqual(count, 273)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 274)])
            self.assertIn("round116_direct_predecessor_round: 115", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-cost-allocation.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-cost-allocation.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 117:
            self.assertEqual(count, 275)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 276)])
            self.assertIn("round117_direct_predecessor_round: 116", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-fiber.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-fiber.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 118:
            self.assertEqual(count, 277)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 278)])
            self.assertIn("round118_direct_predecessor_round: 117", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-face-lattice.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-face-lattice.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 119:
            self.assertEqual(count, 279)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 280)])
            self.assertIn("round119_direct_predecessor_round: 118", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-normal-fan.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-normal-fan.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 120:
            self.assertEqual(count, 281)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 282)])
            self.assertIn("round120_direct_predecessor_round: 119", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-essential-fan.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-essential-fan.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        else:
            self.fail(f"unexpected registry boundary: {through}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
