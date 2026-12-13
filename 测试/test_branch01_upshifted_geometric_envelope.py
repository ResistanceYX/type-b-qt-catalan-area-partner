#!/usr/bin/env python3
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_upshifted_geometric_envelope as branch

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-upshifted-geometric-envelope.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第016轮上移位几何包络验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_upshifted_geometric_envelope.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
ROUND21_WITNESS_SHA256 = "c7e6aca86b44430c1be2b50f92acb259d6fb0980f727360798973e4c99268eeb"
ROUND22_WITNESS_SHA256 = "9caa281c0520055875fec1cb45aa0cee08a2dc0d61a6297d0db0504ef77f3c82"
ROUND23_WITNESS_SHA256 = "a4c5e701a5623cac95da1b40ba38cd98c97aa91b1f37c2e8d93477a9d87c8ac0"
ROUND24_WITNESS_SHA256 = "4f3701e3ab494e6fa1df60ab92d7d8856583527b56239345bcd1d9da87c28064"
ROUND25_WITNESS_SHA256 = "dc68d498db20a62f1408e70042a21d7c3ab4727a739659de7b9ba8dbec25d334"
EXPECTED_WITNESS_SHA256 = "6a69553a3cd22b9a5b20968a0280dfa9a7fada91344bc41dd27d6e504d6dcfcd"
EXPECTED_MODULE_SHA256 = "4de1692ceacc9240850e0dc38846dc009510e0dd67be8a8732a0f86ecb243077"
EXPECTED_INDEPENDENT_SHA256 = "06305e7bea7b13de78ad9c75a610bb6c7501f4452b03ad8c8a57c0c0be153a08"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND15_WITNESS_SHA256 = "0b22d1b48c05e79da0383c3d524606c119dc5ef5f61070a85445a1dbd2f1aba0"
ROUND15_MODULE_SHA256 = "0fe72cb0c3f302504e9490e78d01dd99bf4166bd01f6a910e2074b8b919678ec"
ROUND15_INDEPENDENT_SHA256 = "bb87e71050e34038be8abe502a7df481e56d1a4b19f4378e740355a660b5367a"
ROUND14_WITNESS_SHA256 = "30a17984cfedceb04e2579583d8ffeca30fe1f132291f4ff119a1fad5ef15c88"
ROUND13_WITNESS_SHA256 = "4976be493093b89479ce7ccd6018662507d894a0adb213557176a703bd941458"
ROUND12_WITNESS_SHA256 = "5e5968b30953fe98f8412d4511d36896d2bb815e03c317a8a240978aebd470c8"
ROUND11_WITNESS_SHA256 = "f287e4568f9684bf08696dfaf2538d635ede3ed44f48d89565d6c04194b79790"
ROUND10_WITNESS_SHA256 = "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6"
ROUND9_WITNESS_SHA256 = "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c"
ROUND8_WITNESS_SHA256 = "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592"
ROUND7_WITNESS_SHA256 = "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74"
ROUND6_WITNESS_SHA256 = "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"
ROUND5_WITNESS_SHA256 = "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
ROUND3_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round016Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_metadata_canonical_witness_and_theorem_ids(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(self.raw, branch.canonical_bytes(branch.build_analysis()))
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 16))
        self.assertEqual(metadata["previous_round_commit"],
                         "95d7b4e021c71e6363586dfd3906767b14cd1991")
        self.assertEqual(metadata["recorded_round15_commit_before_transparent_git_repair"],
                         "2a268c49cf5443c86df249592757094821c89b78")
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["cloud_operations_performed"])
        self.assertFalse(metadata["next_round_started"])
        self.assertTrue(metadata["fibonacci_upshifted_dominance_model_classified"])
        self.assertFalse(metadata["second_independent_model_classified"])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         ["B01-T071", "B01-T072", "B01-T073"])
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)

    def test_02_exact_ratio_generating_identity_and_closure(self) -> None:
        for m in range(1, 9):
            weights = branch.fibonacci_coefficients(m)
            for d in range(1, m + 1):
                for r in range(m, m + 7):
                    expected = Fraction(branch.math.comb(r, m - d), branch.math.comb(r, m))
                    self.assertEqual(branch.shifted_binomial_ratio(m, d, r), expected)
                    self.assertEqual(branch.convolution_identity_value(m, d, r, weights[d]),
                                     weights[d] * branch.math.comb(r, m - d))
                    if branch.weighted_ratio(m, d, r, weights[d]) <= 1:
                        self.assertLess(branch.weighted_ratio(m, d, r + 1, weights[d]), 1)
        replay = branch.targeted_audit()
        self.assertEqual(replay, self.result["targeted_audit"])
        self.assertEqual((replay["exact_product_ratio_checks"],
                          replay["generating_identity_checks"],
                          replay["strict_upward_closure_checks"]), (252, 252, 150))
        self.assertEqual(replay["violations"], 0)

    def test_03_geometric_certificate_and_fixed_type_law(self) -> None:
        for lam in (Fraction(1), Fraction(3, 2), Fraction(2)):
            for m in range(1, 11):
                r = branch.math.ceil((1 + lam) * m)
                for d in range(1, m + 1):
                    self.assertLess(branch.weighted_ratio(m, d, r, lam ** d), 1)
        examples = self.result["fixed_type_critical_examples"]
        self.assertEqual([row["weight"] for row in examples], [1, 2, 3, 5])
        self.assertEqual([row["critical_alpha"] for row in examples],
                         ["2", "1+sqrt(2)", "1+3^(1/3)", "1+5^(1/4)"])
        self.assertIn("A_d/(alpha-1)^d", self.result["arbitrary_order_theorems"][0]["statement"])
        self.assertIn("R_d(m)/m->alpha_d", self.result["arbitrary_order_theorems"][1]["statement"])
        self.assertEqual(self.result["definitions"]["general_sharp_limit_condition"],
                         "for every x>1/lambda some fixed d has A_d*x^d>1")

    def test_04_exact_binet_and_integer_golden_threshold(self) -> None:
        coefficients = branch.fibonacci_coefficients(30)
        self.assertEqual(coefficients[:8], (1, 1, 2, 3, 5, 8, 13, 21))
        for d, expected in enumerate(coefficients):
            self.assertEqual(branch.binet_fibonacci(d), (Fraction(expected), Fraction(0)))
        for m in range(1, 101):
            upper = branch.golden_upper_bound(m)
            self.assertTrue(branch.is_golden_ceiling(m, upper))
            self.assertFalse(branch.is_golden_ceiling(m, upper - 1))
            self.assertFalse(branch.is_golden_ceiling(m, upper + 1))
            self.assertTrue(branch.uniform_dominates(m, upper, branch.fibonacci_coefficients(m)))
        self.assertEqual([branch.golden_upper_bound(m) for m in (1, 2, 3)], [3, 6, 8])

    def test_05_first_ranks_and_nonoptimal_sufficient_certificate(self) -> None:
        rows = branch.small_examples()
        self.assertEqual(rows, self.result["small_nonoptimal_examples"])
        self.assertEqual([row["first_uniform_rank"] for row in rows], [1, 3, 5])
        self.assertEqual([row["golden_sufficient_rank"] for row in rows], [3, 6, 8])
        self.assertEqual(rows[1]["weighted_values_at_first"], [3, 2])
        self.assertEqual(rows[2]["weighted_values_at_first"], [10, 10, 3])
        self.assertEqual(rows[1]["previous_rank_failure_types"], [1, 2])
        self.assertEqual(rows[2]["previous_rank_failure_types"], [1, 2])
        self.assertTrue(all(row["sufficient_rank_is_not_optimal"] for row in rows))
        for m in range(1, 13):
            first = branch.first_fibonacci_rank(m)
            self.assertLessEqual(first, branch.golden_upper_bound(m))
            if first > m:
                self.assertFalse(branch.uniform_dominates(
                    m, first - 1, branch.fibonacci_coefficients(m)))

    def test_06_main_byte_identity_and_independent_semantic_replay(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        for command in ([sys.executable, "-m", "typeb.transport.branch01_upshifted_geometric_envelope"],
                        [sys.executable, "-O", "-m", "typeb.transport.branch01_upshifted_geometric_envelope"]):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stdout, self.raw)
            self.assertEqual(completed.stderr, b"")
        expected = (b"independent audit passed: 252 product ratios, 252 generating identities, "
                    b"84 geometric certificates, 25 Binet values, 60 golden thresholds, "
                    b"12 first ranks, 0 violations\n")
        for command in ([sys.executable, str(INDEPENDENT)], [sys.executable, "-O", str(INDEPENDENT)]):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stdout, expected)
            self.assertEqual(completed.stderr, b"")
        completed = subprocess.run([sys.executable, str(INDEPENDENT), "--verify"],
                                   cwd=ROOT, env=environment, check=True, capture_output=True)
        self.assertEqual(completed.stdout, b"")

    def test_07_no_overwrite_registry_and_frozen_identities(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            branch.write_new(self.result, path)
            with self.assertRaises(branch.VerificationError):
                branch.write_new(self.result, path)
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaises(branch.VerificationError):
                branch.verify_witness(path)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 50)
        self.assertEqual(registry["snapshot"]["claim_count"], 142)
        self.assertEqual(len(registry["claims"]), 142)
        self.assertTrue(registry["snapshot"]["second_independent_model_classified"])
        self.assertTrue(registry["snapshot"]["second_independent_model_migration_completed"])
        for key in ("upshifted_geometric_envelope_criterion_proved",
                    "upshifted_fixed_type_rank_law_proved",
                    "fibonacci_uniform_asymptotic_threshold_sharp",
                    "fibonacci_explicit_integer_threshold_proved",
                    "fibonacci_threshold_not_pointwise_optimal",
                    "fibonacci_upshifted_dominance_model_classified"):
            self.assertTrue(registry["snapshot"][key])
        self.assertFalse(registry["snapshot"]["pointwise_optimal_periodic_threshold_classified"])
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            expected = (ROUND1_WITNESS_SHA256 if index <= 8 else
                        ROUND2_WITNESS_SHA256 if index <= 15 else
                        ROUND3_WITNESS_SHA256 if index <= 21 else
                        ROUND4_WITNESS_SHA256 if index <= 27 else
                        ROUND5_WITNESS_SHA256 if index <= 33 else
                        ROUND6_WITNESS_SHA256 if index <= 37 else
                        ROUND7_WITNESS_SHA256 if index <= 41 else
                        ROUND8_WITNESS_SHA256 if index <= 45 else
                        ROUND9_WITNESS_SHA256 if index <= 49 else
                        ROUND10_WITNESS_SHA256 if index <= 53 else
                        ROUND11_WITNESS_SHA256 if index <= 57 else
                        ROUND12_WITNESS_SHA256 if index <= 61 else
                        ROUND13_WITNESS_SHA256 if index <= 64 else
                        ROUND14_WITNESS_SHA256 if index <= 67 else
                        ROUND15_WITNESS_SHA256 if index <= 70 else EXPECTED_WITNESS_SHA256 if index <= 73 else
                            "b228c75b94b85f232dc69f6300728ebc3bab6dfd7459c7586f0ac6563e3d808d" if index <= 76 else
                                "bb9622a02a8140be4e085a055d8d3b44ea75c5c0e2e3aadcc81d5b929eece7d7" if index <= 79 else
                                    "10b6b2d5dbcc43f3b2cf60420e4f45e0f70bdb26e701c9217e88234e2f1c5fc7" if index <= 82 else "cb1dbf6823ff85b2278799f41d4ad751599dd40805eb6e46497f93af3e77dd08" if index <= 85 else ROUND21_WITNESS_SHA256 if index <= 88 else ROUND22_WITNESS_SHA256 if index <= 89 else ROUND23_WITNESS_SHA256 if index <= 90 else ROUND24_WITNESS_SHA256 if index <= 92 else ROUND25_WITNESS_SHA256 if index <= 94 else "5a3bf35726e0c7147cc86e54b774adda34d35f8ca19a8e08a043323f62127568" if index <= 96 else "fd573aaba131adaaf208fe43300c4763c18b169f961fed8ee9e8f7e042a8bdb4" if index <= 98 else "2028c03605edf1e32eaf6991d73598ebe69424725c6c68af0afdb9f0a4236c67" if index <= 100 else "87c4c0bd489919bd267dbbee3f5a3db3f523f45ae3c8fb63e70ed985be895f04" if index <= 102 else "494150db07d5c8765df448dfe9653fd3886fe772371968f3c25fc70dea6911c2" if index <= 104 else "fb18b21d502bf4957ad88d25aba07ae015970962e3a79aca39d33a4d05dfa093" if index <= 105 else "48e2a295d569a21a4521f0c97a7027af47fa4b2270b129fdd23c44eb33e59ca5" if index <= 106 else "85c8d7a88c4fc57284024abe7a6c1679c795bd640598f2b3d5d0796f7f1846cc" if index <= 107 else "1d70021351e90d610481bc1b3b9c80971ae9c8aba63a0904abfdf1af482504b9" if index <= 109 else "56b518bfe533f13b756bbb45297f4e323310345fbbd679d178ec34542f85bdc5" if index <= 111 else "afb3c38a3ca36fb61b843b5ba696c6ff2e1ae72c2cad0619b82be833828cd00d" if index <= 113 else "ea88e3084f6f1b0801f7f171e4c4cb563ccf1bcd730c4d5670e6a6b5f1178933" if index <= 116 else "a451cc94e6ce50023faa5b147b2082513ef18ce1735a76ab2cb337321f86fd08" if index <= 118 else "2e7fe22f68f66502a3c8962bad2300110c8d8925e9f13528ad27b78dd3cd1e22" if index <= 120 else "1671a4aff8cac135034019f8c4c9f8904cb04b0d4ab4644aaf940bc0e4db3346" if index <= 122 else "132ce2cf3d3a0a3e6e8cda82131df7e22dcfbaa51495ac3bed83ef385e7f55b9" if index <= 124 else "80d5ae5bd3843eed3432ad0ab25f7d21cef34f7d49666338ef3673e5247370a3" if index <= 126 else "4206efe30163c298934b46bb1a25bb9c75ffc299f90ee0baefc7584a6d55dd59" if index <= 128 else "f7143b04623cc3ced66c8e56b142566354c94050b3c41f4678810b84b8e0a3af" if index <= 130 else "9c07be33ee04abd58185ce7435e07d0551bca34e983d29299e5c110f0c75807c" if index <= 132 else "3ab9aed05ab11116dd177453b25555a72ce14300b85c797ef9c70a3d2f6172c8" if index <= 134 else "1d12b67f86ebc22f63e7bed58cfdfdb3c7bc88ddea57615aa9062792b93b89e2" if index <= 136 else "4ad4917d654254053a4f73e58a301ad39afede1f77b0ee4f16659659e0af8479" if index <= 138 else "2eac1683f53d63d7b16b944364d6d7f5e14d02bc204338f647d6c1dc7d507f53" if index <= 140 else "485ae972b0d9172b3b8f5c186761da4176fd73ffa90923802fbdd67cd277d153")
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        matches = list((ROOT / "见证" / "运输").glob("*upshifted-geometric-envelope*.json"))
        self.assertEqual(matches, [WITNESS])

    def test_08_documents_old_freezes_ast_and_safety_boundaries(self) -> None:
        theorem = ROOT / "文档" / "分支01" / "定理" / "上移位二项式几何包络与Fibonacci黄金渐近.md"
        thought = ROOT / "思维过程" / "分支01" / "第016轮-2026-12-12.md"
        self.assertTrue(theorem.is_file())
        self.assertTrue(thought.is_file())
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_binomial_convolution_asymptotic.py", ROUND15_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第015轮二项式卷积渐近验证.py", ROUND15_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-binomial-convolution-asymptotic.json", ROUND15_WITNESS_SHA256),
            (ROOT / "见证" / "运输" / "branch01-shifted-binomial-mixed-certificate.json", ROUND14_WITNESS_SHA256),
            (ROOT / "见证" / "运输" / "branch01-shifted-binomial-dominance.json", ROUND13_WITNESS_SHA256),
            (ROOT / "见证" / "运输" / "branch01-selection-transport-attainment.json", ROUND12_WITNESS_SHA256),
            (ROOT / "README.md", EXPECTED_ROOT_README_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))
        ast.parse(MODULE.read_text(encoding="utf-8"))
        ast.parse(INDEPENDENT.read_text(encoding="utf-8"))
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        for forbidden in ("ortools", "data/polynomials", "saved_target_compared\": True", "if False"):
            self.assertNotIn(forbidden, combined)
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("open(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
