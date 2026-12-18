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

from typeb.transport import branch01_gaussian_limit_offset as branch

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-limit-offset.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第027轮高斯极限偏移验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_gaussian_limit_offset.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
THEOREM = ROOT / "文档" / "分支01" / "定理" / "高斯有限族极限偏移与临界符号.md"
EXPECTED_WITNESS_SHA256 = "fd573aaba131adaaf208fe43300c4763c18b169f961fed8ee9e8f7e042a8bdb4"
EXPECTED_MODULE_SHA256 = "6721de0ef63eaaee291e09a1cb47b4595c0a6d2309c0f2fafd27daa12df31da3"
EXPECTED_INDEPENDENT_SHA256 = "7977a8b7e530e2ccd7a74a509b463353b16c10a82b2cecab483b332c304669ed"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND26_WITNESS_SHA256 = "5a3bf35726e0c7147cc86e54b774adda34d35f8ca19a8e08a043323f62127568"
ROUND26_MODULE_SHA256 = "301a320d044810c55c585d12164312241dc7dfdea0bf992323bbf4d54388f10b"
ROUND26_INDEPENDENT_SHA256 = "bac602b092db075bad83203cbf13afc3eb505a15af3f5b36e2ae22cdc3a5404e"
ROUND25_WITNESS_SHA256 = "dc68d498db20a62f1408e70042a21d7c3ab4727a739659de7b9ba8dbec25d334"
ROUND24_WITNESS_SHA256 = "4f3701e3ab494e6fa1df60ab92d7d8856583527b56239345bcd1d9da87c28064"
ROUND23_WITNESS_SHA256 = "a4c5e701a5623cac95da1b40ba38cd98c97aa91b1f37c2e8d93477a9d87c8ac0"
ROUND22_WITNESS_SHA256 = "9caa281c0520055875fec1cb45aa0cee08a2dc0d61a6297d0db0504ef77f3c82"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round027Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_metadata_canonical_witness_and_theorem_ids(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(self.raw, branch.canonical_bytes(branch.build_analysis()))
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 27))
        self.assertIsNone(metadata["previous_round_commit"])
        self.assertFalse(metadata["previous_round_commit_available"])
        self.assertEqual(metadata["previous_round_witness_sha256"], ROUND26_WITNESS_SHA256)
        self.assertTrue(metadata["rounds_022_through_026_uncommitted_due_to_missing_git_metadata"])
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started"):
            self.assertFalse(metadata[key])
        for key in ("second_independent_model_migration_completed",
                    "gaussian_fixed_type_limit_offset_classified",
                    "gaussian_critical_limit_sign_classified",
                    "gaussian_finite_family_limit_offset_classified",
                    "gaussian_finite_family_modification_offset_variation_proved"):
            self.assertTrue(metadata[key])
        for key in ("gaussian_infinite_family_limit_offset_classified",
                    "second_independent_model_pointwise_first_rank_classified",
                    "second_independent_model_variational_recoil_law_classified",
                    "binomial_root_slope_formula_transferred_verbatim",
                    "arbitrary_finite_coefficient_decrease_classified",
                    "original_problem_solved"):
            self.assertFalse(metadata[key])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         ["B01-T097", "B01-T098"])
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(len(self.raw), 17109)

    def test_02_limit_and_exact_critical_product_trichotomy(self) -> None:
        statement = self.result["arbitrary_order_theorems"][0]["statement"]
        for phrase in ("For every real q>1", "H_{m,d,q}(2m+s)->q^(d(s+d))",
                       ">1 for h>0, =1 for h=0, and <1 for h<0",
                       "negative-critical correction is necessary"):
            self.assertIn(phrase, statement)
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in ("定理 B01-T097", "精确符号定理", "从1的下侧趋近极限",
                       "不声称小 \\(m\\) 的逐点公式"):
            self.assertIn(phrase, text)
        for q in (2, 3, 5):
            for d in range(1, 5):
                for h in (-2, 0, 2):
                    u = h - d
                    a = branch.previous.q_power(q, d * h)
                    for m in (12, 24):
                        ratio = branch.previous.gaussian_ratio(q, m, d, 2 * m + u)
                        product = Fraction(1)
                        for t in range(1, d + 1):
                            product *= Fraction(q ** (m - d + t) - branch.previous.q_power(q, -h),
                                                q ** (m - d + t) - 1)
                        self.assertEqual(ratio / a, product)
                        expected = (h > 0) - (h < 0)
                        self.assertEqual(branch.compare(ratio, a), expected)

    def test_03_fixed_type_offset_and_naive_ceiling_counterexample(self) -> None:
        expected = [
            (2, 1, Fraction(1, 4), -3, -2, True),
            (2, 2, Fraction(1), -2, -2, True),
            (2, 2, Fraction(16), 0, 0, True),
            (3, 1, Fraction(1, 2), -1, -1, False),
            # An integer power of q need not make theta integral.
            (2, 2, Fraction(2), -1, -1, False),
        ]
        for q, d, a, base, offset, critical in expected:
            data = branch.eventual_offset_data(q, d, a)
            self.assertEqual((data["base_offset"], data["eventual_offset"], data["critical"]),
                             (base, offset, critical))
            for m in (12, 24):
                self.assertEqual(branch.previous.fixed_type_rank(a, q, m, d), 2 * m + offset)
        q, coefficients = branch.model_coefficients("negative_critical")
        self.assertEqual(branch.previous.fixed_type_rank(coefficients[1], q, 3, 1), 4)
        self.assertLess(branch.previous.gaussian_ratio(q, 3, 1, 3), Fraction(1, 4))
        text = THEOREM.read_text(encoding="utf-8")
        self.assertIn("预测秩3，实际秩4", text)

    def test_04_exact_audits_replays_and_dynamic_certificate_counts(self) -> None:
        audit = self.result["gaussian_limit_offset_audit"]
        self.assertEqual(audit["exact_finite_family_rank_checks"], 52)
        self.assertEqual(audit["fixed_type_eventual_rank_checks"], 118)
        self.assertEqual(audit["critical_exact_sign_checks"], 75)
        self.assertEqual(audit["noncritical_limit_checks"], 43)
        self.assertEqual(audit["finite_modification_rank_pairs"], 8)
        self.assertEqual(audit["per_model_family_rows"],
                         {"negative_critical": 9, "zero_critical": 9,
                          "positive_critical": 9, "noncritical_finite": 9,
                          "mixed_modification": 8})
        self.assertEqual(len(audit["rank_replays"]), 18)
        self.assertEqual(len(audit["modification_replays"]), 8)
        counterexample = audit["naive_ceiling_counterexample"]
        self.assertEqual((counterexample["m"], counterexample["naive_predicted_rank"],
                          counterexample["actual_rank"], counterexample["critical_height"]),
                         (3, 3, 4, -2))
        rows = audit["rank_replays"]
        negative = next(row for row in rows if row["model"] == "negative_critical" and
                        row["m"] == 24)
        self.assertEqual((negative["base_offsets"], negative["eventual_offsets"],
                          negative["direct_family_rank"]), ({"1": -3}, {"1": -2}, 46))
        positive = next(row for row in rows if row["model"] == "positive_critical" and
                        row["m"] == 24)
        self.assertEqual((positive["family_offset"], positive["direct_family_rank"]), (0, 48))
        noncritical = next(row for row in rows if row["model"] == "noncritical_finite" and
                           row["m"] == 24)
        self.assertEqual(noncritical["eventual_offsets"], {"1": -1, "2": -1, "3": -2})
        self.assertEqual(noncritical["direct_family_rank"], 47)
        for model in branch.MODELS:
            m = branch.model_m_values(model)[-1]
            q, coefficients = branch.model_coefficients(model)
            row = branch.family_certificate(model, coefficients, m)
            self.assertTrue(row["exact_limit_criterion_verified"])
            self.assertTrue(row["exact_fixed_and_family_ranks_verified"])
        self.assertTrue(audit["finite_audits_are_not_the_general_proof"])
        self.assertTrue(audit["finite_results_are_not_used_to_fit_formulas"])
        self.assertEqual(audit["violations"], 0)

    def test_05_finite_family_modification_variation_and_strict_scope(self) -> None:
        statement = self.result["arbitrary_order_theorems"][1]["statement"]
        for phrase in ("any fixed nonempty finite type set", "least integer s",
                       "old/new rank difference is eventually the explicit constant",
                       "Infinite-family tail sealing", "not claimed"):
            self.assertIn(phrase, statement)
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in ("定理 B01-T098", "任意有限族的极限偏移", "最终精确首秩",
                       "无限类型尾部的一致封尾"):
            self.assertIn(phrase, text)
        rows = self.result["gaussian_limit_offset_audit"]["modification_replays"]
        for row in rows:
            self.assertEqual((row["old_offset"], row["new_offset"],
                              row["predicted_eventual_change"], row["actual_change"]),
                             (0, 2, 2, 2))
            self.assertEqual(row["new_rank"] - row["old_rank"], 2)
        last = rows[-1]
        self.assertEqual((last["m"], last["old_rank"], last["new_rank"]), (24, 48, 50))
        for phrase in ("Infinite Gaussian families", "arbitrary all-m pointwise ranks",
                       "no Round-028 work is started"):
            self.assertIn(phrase, self.result["scope_boundary"])

    def test_06_main_byte_identity_and_independent_semantic_replay(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        module_name = "typeb.transport.branch01_gaussian_limit_offset"
        for command in ([sys.executable, "-m", module_name],
                        [sys.executable, "-O", "-m", module_name]):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stdout, self.raw)
            self.assertEqual(completed.stderr, b"")
        expected = (b"independent audit passed: 52 exact finite-family ranks, "
                    b"118 fixed-type offsets, 75 critical signs, 43 noncritical limits, "
                    b"8 modification pairs, 18 replay rows, 0 violations\n")
        for command in ([sys.executable, str(INDEPENDENT)],
                        [sys.executable, "-O", str(INDEPENDENT)]):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stdout, expected)
            self.assertEqual(completed.stderr, b"")
        for command in ([sys.executable, "-m", module_name, "--verify"],
                        [sys.executable, str(INDEPENDENT), "--verify"]):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stdout, b"")
            self.assertEqual(completed.stderr, f"verified {WITNESS}\n".encode())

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
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(len(registry["claims"]), 281)
        for key in ("second_independent_model_classified",
                    "second_independent_model_migration_completed",
                    "gaussian_fixed_type_limit_offset_classified",
                    "gaussian_critical_limit_sign_classified",
                    "gaussian_finite_family_limit_offset_classified",
                    "gaussian_finite_family_modification_offset_variation_proved"):
            self.assertTrue(registry["snapshot"][key])
        for key in ("gaussian_infinite_family_limit_offset_classified",
                    "gaussian_infinite_family_finite_modification_offset_variation_proved",
                    "second_independent_model_variational_recoil_law_classified"):
            self.assertTrue(registry["snapshot"][key])
        for key in (
                    "binomial_root_slope_formula_transferred_verbatim",
                    "arbitrary_finite_coefficient_decrease_classified",
                    "original_problem_solved"):
            self.assertFalse(registry["snapshot"][key])
        self.assertTrue(registry["snapshot"]["second_independent_model_pointwise_first_rank_classified"])
        boundaries = (
            (8, "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"),
            (15, "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"),
            (21, "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"),
            (27, "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"),
            (33, "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"),
            (37, "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"),
            (41, "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74"),
            (45, "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592"),
            (49, "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c"),
            (53, "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6"),
            (57, "f287e4568f9684bf08696dfaf2538d635ede3ed44f48d89565d6c04194b79790"),
            (61, "5e5968b30953fe98f8412d4511d36896d2bb815e03c317a8a240978aebd470c8"),
            (64, "4976be493093b89479ce7ccd6018662507d894a0adb213557176a703bd941458"),
            (67, "30a17984cfedceb04e2579583d8ffeca30fe1f132291f4ff119a1fad5ef15c88"),
            (70, "0b22d1b48c05e79da0383c3d524606c119dc5ef5f61070a85445a1dbd2f1aba0"),
            (73, "6a69553a3cd22b9a5b20968a0280dfa9a7fada91344bc41dd27d6e504d6dcfcd"),
            (76, "b228c75b94b85f232dc69f6300728ebc3bab6dfd7459c7586f0ac6563e3d808d"),
            (79, "bb9622a02a8140be4e085a055d8d3b44ea75c5c0e2e3aadcc81d5b929eece7d7"),
            (82, "10b6b2d5dbcc43f3b2cf60420e4f45e0f70bdb26e701c9217e88234e2f1c5fc7"),
            (85, "cb1dbf6823ff85b2278799f41d4ad751599dd40805eb6e46497f93af3e77dd08"),
            (88, "c7e6aca86b44430c1be2b50f92acb259d6fb0980f727360798973e4c99268eeb"),
            (89, ROUND22_WITNESS_SHA256), (90, ROUND23_WITNESS_SHA256),
            (92, ROUND24_WITNESS_SHA256), (94, ROUND25_WITNESS_SHA256),
            (96, ROUND26_WITNESS_SHA256), (98, EXPECTED_WITNESS_SHA256), (100, "2028c03605edf1e32eaf6991d73598ebe69424725c6c68af0afdb9f0a4236c67"), (102, "87c4c0bd489919bd267dbbee3f5a3db3f523f45ae3c8fb63e70ed985be895f04"), (104, "494150db07d5c8765df448dfe9653fd3886fe772371968f3c25fc70dea6911c2"), (105, "fb18b21d502bf4957ad88d25aba07ae015970962e3a79aca39d33a4d05dfa093"), (106, "48e2a295d569a21a4521f0c97a7027af47fa4b2270b129fdd23c44eb33e59ca5"), (107, "85c8d7a88c4fc57284024abe7a6c1679c795bd640598f2b3d5d0796f7f1846cc"), (109, "1d70021351e90d610481bc1b3b9c80971ae9c8aba63a0904abfdf1af482504b9"), (111, "56b518bfe533f13b756bbb45297f4e323310345fbbd679d178ec34542f85bdc5"), (113, "afb3c38a3ca36fb61b843b5ba696c6ff2e1ae72c2cad0619b82be833828cd00d"), (116, "ea88e3084f6f1b0801f7f171e4c4cb563ccf1bcd730c4d5670e6a6b5f1178933"), (118, "a451cc94e6ce50023faa5b147b2082513ef18ce1735a76ab2cb337321f86fd08"), (120, "2e7fe22f68f66502a3c8962bad2300110c8d8925e9f13528ad27b78dd3cd1e22"), (122, "1671a4aff8cac135034019f8c4c9f8904cb04b0d4ab4644aaf940bc0e4db3346"), (124, "132ce2cf3d3a0a3e6e8cda82131df7e22dcfbaa51495ac3bed83ef385e7f55b9"), (126, "80d5ae5bd3843eed3432ad0ab25f7d21cef34f7d49666338ef3673e5247370a3"), (128, "4206efe30163c298934b46bb1a25bb9c75ffc299f90ee0baefc7584a6d55dd59"), (130, "f7143b04623cc3ced66c8e56b142566354c94050b3c41f4678810b84b8e0a3af"), (132, "9c07be33ee04abd58185ce7435e07d0551bca34e983d29299e5c110f0c75807c"), (134, "3ab9aed05ab11116dd177453b25555a72ce14300b85c797ef9c70a3d2f6172c8"), (136, "1d12b67f86ebc22f63e7bed58cfdfdb3c7bc88ddea57615aa9062792b93b89e2"), (138, "4ad4917d654254053a4f73e58a301ad39afede1f77b0ee4f16659659e0af8479"),
            (140, "2eac1683f53d63d7b16b944364d6d7f5e14d02bc204338f647d6c1dc7d507f53"),
            (142, "485ae972b0d9172b3b8f5c186761da4176fd73ffa90923802fbdd67cd277d153"),
            (144, "d0523268adbafd6a95f1f8bddec604da670b94f35d3fe2708bcd9959161f5389"),
            (146, "d88e5c460a1f0fd4317e9d7d67e96f55e205f0d34472ba9f7caba2fd11a0d22f"),
            (148, "8445a5c189685232ea760682aeda36d281f7ba09e3a1743a483dfe1cc13b9c4a"),
            (150, "75da8a36262f7545ece625ffd2025759859c787cc74724827a8805fe0e67603f"),
            (152, "d6949e4cbfef8ac7189a5319a053303460e54b7dbbdab97bc2c504fdce4d3758"),
            (154, "520fb83f09c585c082a926b112bddad389fa0f7ad751997ea689b15f6db0de3b"),
            (156, "5d857da37928b40166f26a3d53fed0da2316a0e5277ef1de2e0f0304920b3508"), (158, "af0ac8586e757bf327e0da7cd41c317de8f4cda8e624bf5cfcb2e27980173701"), (160, "2517501bee2fc73eceed25c01655925f4fac443aff5c9f211778857ecfb3535e"), (162, "36c56fa3f48b66a0253fafab9f79cb2549b474e90a3032802758022d910b45ec"), (164, "50a3751fcf488e892cea2ced043f20c6fa35fe7b90318539dca9bd90b1ead8fb"), (166, "83d06cb7dcb5428dd55fb8411684229c41540198b02633e6f9a76d5ed134a018"), (168, "ab96dde2f54840ff107319e192f8a9760e077090a258a0073acca60a3ef893e9"), (171, "843e159a5ab563456a3047766bfb47cdf6d1bf996b3a45e4a951e9b56aa8bdaf"), (173, "64fa1083daba3fff1113795ba5a71221c56d1ad41fab6dd9bb593c43c2e516ef"), (175, "21bbb8f18d6e1c05b70e315db642306d73a5daf2c24fa2b612193817cce0dd7d"), (177, "53c3dda3f22ac8b29f5161470deae8f92b45cc4dbd64fc12b0adcb9512dda8bb"), (179, "09e34ae69dfe4e7caebd91b11a55c3f6bd05dd041238e65798efb3b027d3f7d2"), (181, "02e275e1c4e66fa2c93faa2a24b90928f53d23bda16c5f5b6c755d8051272135"), (183, "a0253e777b6975c16263e6b3e19bfa4816035a40f73d489934da5c31ac10cb62"), (185, "6560d02e3adde5ff48d618a3b130d07477aef02664b06bdc095fca21bb23f254"), (187, "074b302792ff70c02329d3ecbdc1d89979ade58f3c17c23ebb7503eeb5da3c73"), (189, "42ea0c37092a2e63210c42961db0e74b171883eb2d155a3f9e874ce228c5a5ea"), (191, "07fe3c69a49e999652281d4546a7a31eba29f8666b3c17c754b20c29dc6d9285"), (193, "cab62258c6e6cc2cf4b492ab8355a2847c836c889f22c326ca6a7922920340f5"), (195, "46ae9068cabd8e5aa55f331ead374f21d27a001cff8f75125c9987c5f8d931a3"), (197, "65387189390cd08e6346a4fd262a593f8dd9bd58920eb18e5febf6d83cc98aae"), (199, "008144ee736242d7e686c310ee43707715651324f8891cb76cf0e54676d8b61a"), (201, "4cab8bb23410e6fbd5446eeb0f6b2ab472a2d85e186bc325ad42343e407ca113"), (203, "04857a1067a88bd98ff40adb506d0f11318f6878741ed798f70f16d1aa69f955"), (205, "e70ceb579bc1617c995046729e2ffe855a9d898589d4fcf48314dc297b15a715"), (207, "4d0f88f147c33813f1c3d93767ee301e3371049a2c94ef6378d1d8c0e1d114ce"), (209, "f0a64d4810d51cf894305e5310efd090ff098ce356574142a4849decf723c622"), (211, "688b7e45019f5469e2a694fa112c5f658b67acd34b9a5d28751cd43500b1123d"), (213, "2163e16c31307dc9e95fa5bce8e77e8cbf8f05fa84e999ddd39c5a1b34516c3f"), (215, "ba3827278aa3ff4f5383f5ed890026e2b7c27e47b18d7029e0570e3bf89de62f"), (217, "e2955a1011b60edb67ac5f684367faee234b84433ae1bf5b991d788c0af5f494"), (219, "dea4181288d0b4353729348326b0b67d0d598a39d1149f57f4f3d7be7d98a98c"), (221, "9f9f7043c34855952c624b64235eaf40a440c511515112722ee88f282c388a9c"), (223, "7660009568ff82d7c8ce613ad899f028604506633515a144852b8b763b10f0c5"), (225, "710d5aedf0f593698ad84b105639ac14e4ae15c71de772bc020b70cb3463b010"), (227, "bc629a82f0aa15ceda840f0067aa332183cfa10a81ad2684490ca1955a1317c6"), (229, "707bf0d9c4e1d705eba2de7d40d9fe3cbe489bb2f365907ba6d8ffa463ff8890"), (231, "2e8e05ef12454d741c7059be66f9d10e6d4ccfd59089b0432455de90a0bec140"), (233, "0dd6d79e3b23f3d1d47a5adf3fe35d16b74adecc29de6f3f9ad35126e898bf06"), (235, "81bc853987df3c7b4b1ae4c162f35fef1d9a3258c1c29a685e6d1c8d0bd5702e"), (237, "9ebadd94d3f0fb4e73aa5af6371aa57e849041d7a5f80379cb9114e7aca8caa8"), (239, "6a2eece172e7f663aca764c488247161f00dd2540f2a2a2be888db249e2a3dc1"), (241, "3597af436c7897698711cd26cc60d63502bd9f9d8ec0f536825da874886120f9"), (243, "649c65a31aaf42fb1eb70ff829b86360664a857c083c8c567c75e47e971beed7"), (245, "a2a053d93055b2bacfa00ef616063f67155df4c1c0f29e62fcf8298be519276f"), (247, "97c464d04aea85389ace26369d3cf7fc103334d3950135059c83b5682520b022"), (249, "a1d89be6a60e36afd0fa06c0e1c28afa3cd584863782af1e378c019c3453d871"), (251, "c5508ef278d175a369b3e0a065083803d2f57760515d39b770d96e595124e4f3"), (253, "c643226c63da0fe5fc27fc5c27994b2a058a6a870167a57ce4adcd84fde86e90"), (255, "44a04e193ce3e8ecb1d2ea0b135484bd5009edc53a37a274b631e6393c6d0aa1"), (257, "cfebdc140fe0d2863bf46fdaede1994e2e2daac38c65e6aaaf419ca27a5ecca9"), (259, "93bc9c0e23c4f90a6b5fa7f7fd8665b304420c5826f69e38a1f72089aed71a71"), (261, "d9101461a1ba34a7a47d723608dde6bf6d4bf66d281c059639f6933c4a087b0d"), (263, "942cc2b431adfe1afa20fd4dbcf406dc04daa8fd10ca0f8946b972166e5046df"), (265, "acd4d7832d8622cf46ee961bdeb0b9198f9ce33952be17bf2c10200bf88abb1e"), (267, "c8142080800623db05e879a82285662dcf4f07fe1b9cb70128e1ef8268ef4426"), (269, "e19aa424ebda1a212a3326bb17880b6ed9c480ed1d5a7d534df83018b81a9f7a"), (271, "d81c57386b09eb3f40c5e336597696eaef9b53af5a2f8d19430468126146de9c"), (273, "5c92e4c234ce13067f7f2dfa6236627307c73c265322f7cd0165c6e83e765bed"), (275, "8873fcc3dd4894fa4735600fbf3a0e6c55942a8e156e3bfc9d96d97e36a9c246"), (277, "919b593f4dc4b018feb5aeed6d6c9689055f5b542a6047969c93a2771c8155d5"), (279, "eb66e0c990ebc64f49a9fc2a94baf7be08d34d60072b963c717277b4a6a9085e"), (281, "f33ad311293cc295348a42d824dccf0dd1143a8a271c4b82e9ab3a520089814b"),
        )
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            expected_hash = next(value for upper, value in boundaries if index <= upper)
            self.assertEqual(claim["witnesses"][0]["sha256"], expected_hash)
            witness_path = ROOT / claim["witnesses"][0]["path"]
            self.assertEqual(sha256(witness_path), expected_hash)
            if index in (97, 98):
                self.assertEqual(claim["witnesses"][0]["path"],
                                 "见证/运输/branch01-gaussian-limit-offset.json")
            if index in (99, 100):
                self.assertEqual(claim["witnesses"][0]["path"],
                                 "见证/运输/branch01-gaussian-infinite-offset.json")
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        matches = list((ROOT / "见证" / "运输").glob("*gaussian-limit-offset*.json"))
        self.assertEqual(matches, [WITNESS])

    def test_08_documents_old_freezes_ast_and_safety_boundaries(self) -> None:
        thought = ROOT / "思维过程" / "分支01" / "第027轮-2026-12-13.md"
        for path in (THEOREM, thought, ROOT / "分支01" / "README.md",
                     ROOT / "分支01" / "成果.md", ROOT / "分支01" / "复现.md"):
            self.assertTrue(path.is_file())
        thought_text = thought.read_text(encoding="utf-8")
        for phrase in ("负临界", "朴素公式", "等号不含趋近方向", "无限族极限偏移"):
            self.assertIn(phrase, thought_text)
        reproduction = (ROOT / "分支01" / "复现.md").read_text(encoding="utf-8")
        for phrase in ("B01-T097", "s_{q,d}(A)", "previous_round_commit",
                       "第026轮历史数学口径", "第025轮历史数学口径"):
            self.assertIn(phrase, reproduction)
        self.assertFalse([b for b in reproduction.encode() if b < 32 and b not in (9, 10, 13)])
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_gaussian_second_model.py", ROUND26_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第026轮高斯第二模型验证.py", ROUND26_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-gaussian-second-model.json", ROUND26_WITNESS_SHA256),
            (ROOT / "见证" / "运输" / "branch01-finite-modification-core.json", ROUND25_WITNESS_SHA256),
            (ROOT / "见证" / "运输" / "branch01-finite-prefix-excitation.json", ROUND24_WITNESS_SHA256),
            (ROOT / "README.md", EXPECTED_ROOT_README_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))
        main_text = MODULE.read_text(encoding="utf-8")
        independent = INDEPENDENT.read_text(encoding="utf-8")
        for path in (MODULE, INDEPENDENT, Path(__file__)):
            ast.parse(path.read_text(encoding="utf-8"))
        combined = main_text + independent
        for forbidden in ("ortools", "data/polynomials", "saved_target_compared\": True",
                          "if False", "DEFAULT_WITNESS.read_bytes"):
            self.assertNotIn(forbidden, combined)
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("open(", independent)
        self.assertEqual(independent.count("read_bytes("), 1)
        self.assertIn("if args.verify:", independent)
        self.assertFalse((ROOT / ".git").exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
