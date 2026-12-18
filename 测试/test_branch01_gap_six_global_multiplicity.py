#!/usr/bin/env python3
from __future__ import annotations

import ast
import collections
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_gap_six_global_multiplicity as branch
from typeb.transport import branch01_residual_fixed_gap_fibers as residual
from typeb.transport import branch01_gap_five_token_fibers as gap5

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gap-six-global-multiplicity.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第007轮gap六全局重数验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_gap_six_global_multiplicity.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
ROUND21_WITNESS_SHA256 = "c7e6aca86b44430c1be2b50f92acb259d6fb0980f727360798973e4c99268eeb"
ROUND22_WITNESS_SHA256 = "9caa281c0520055875fec1cb45aa0cee08a2dc0d61a6297d0db0504ef77f3c82"
ROUND23_WITNESS_SHA256 = "a4c5e701a5623cac95da1b40ba38cd98c97aa91b1f37c2e8d93477a9d87c8ac0"
ROUND24_WITNESS_SHA256 = "4f3701e3ab494e6fa1df60ab92d7d8856583527b56239345bcd1d9da87c28064"
ROUND25_WITNESS_SHA256 = "dc68d498db20a62f1408e70042a21d7c3ab4727a739659de7b9ba8dbec25d334"
EXPECTED_WITNESS_SHA256 = "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74"
EXPECTED_MODULE_SHA256 = "4a1cff7641d75298e88e32a141f1473f9fcdc05f11c14d697b2406919e65cecb"
EXPECTED_INDEPENDENT_SHA256 = "838f41964ac1b48ebb037dfd395a042ad39721115a1c927b7cee4717b746ca04"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND6_WITNESS_SHA256 = "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"
ROUND6_MODULE_SHA256 = "bd7edb0f973602bd068dc5dafe7816f7e325c97b0ebdae92d55c439624f42287"
ROUND6_INDEPENDENT_SHA256 = "2839d6c84fff3e1d3459ed77c524f743074a360539681016db7474922469f1f4"
ROUND5_WITNESS_SHA256 = "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
ROUND3_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round007Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_metadata_scope_and_claims(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 82943)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 7))
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started",
                    "arbitrary_gap_closed_form_multiplicities_classified",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key])
        for key in ("gap_five_to_noncontact_gap_six_bijection_classified",
                    "noncontact_gap_six_full_fibers_classified",
                    "noncontact_gap_six_sharp_maximum_classified",
                    "unified_external_token_bounds_classified",
                    "all_gap_six_cross_order_maximum_classified",
                    "periodic_contact_dominates_from_rank_five",
                    "old_max_conjecture_disproved"):
            self.assertTrue(metadata[key])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         [f"B01-T{index:03d}" for index in range(38, 42)])

    def test_02_noncontact_gap5_bijection_words_and_order_three_boundary(self) -> None:
        checked = 0
        for n in range(3, 8):
            readings = list(branch.noncontact_readings(n))
            self.assertEqual(len(readings), (n - 1) * 2 ** (n - 3))
            words = set()
            for heavy, rows in readings:
                member = branch.noncontact_member(n, heavy, rows, True, n <= 5, True)
                member5 = gap5.gap5_member(n, heavy, rows, False)
                self.assertEqual(member["even_rows"], member5["even_rows"])
                self.assertEqual(set(member["zero_rows"]),
                                 set(member5["zero_rows"]) | {n - 1})
                self.assertEqual(member["area"], member5["area"] + 1)
                self.assertIn(member["skeleton"], branch.NONCONTACT_LABELS)
                words.add(member["word"])
                checked += 1
            self.assertEqual(len(words), len(readings))
        self.assertEqual(checked, 160)
        order_three = [branch.noncontact_member(3, 0, rows, True, True, True)
                       for rows in ((), (1,))]
        self.assertEqual({member["skeleton"] for member in order_three},
                         {"T(2,3,1)", "T(3,3,1)"})

    def test_03_actual_ballot_words_match_two_family_model_key_by_key(self) -> None:
        saved = {row["order"]: row for row in self.result["finite_actual_word_crosschecks"]}
        for n in range(1, 11):
            row = branch.actual_model_crosscheck(n)
            self.assertEqual(row, saved[n])
            self.assertEqual(row["actual_path_count"], math.comb(2 * n, n))
            self.assertEqual((row["missing_actual_words"], row["unexpected_model_words"],
                              row["missing_or_unexpected_keys"]), (0, 0, 0))
        self.assertEqual(sum(row["actual_path_count"] for row in saved.values()), 250952)
        self.assertEqual(sum(row["actual_gap_six_path_count"] for row in saved.values()), 3840)

    def test_04_complete_model_census_and_external_bounds(self) -> None:
        saved = {row["order"]: row for row in self.result["finite_model_census"]}
        for n in range(11, 17):
            row = branch.model_census(n)
            self.assertEqual(row, saved[n])
            self.assertEqual((row["global_bound_violations"],
                              row["external_bound_violations"]), (0, 0))
        self.assertEqual(sum(row["model_word_count"] for row in saved.values()), 602112)
        self.assertEqual(sum(row["distinct_key_count"] for row in saved.values()), 464608)
        maxima = {}
        for row in saved.values():
            for external_size, rank, size in row["external_rank_maximum_multiplicity"]:
                maxima[(external_size, rank)] = max(maxima.get((external_size, rank), 0), size)
        self.assertEqual(maxima[(1, 4)], 7)
        self.assertEqual(maxima[(2, 4)], 6)
        self.assertEqual(maxima[(3, 0)], 2)
        self.assertEqual(maxima[(3, 1)], 3)
        self.assertEqual(maxima[(4, 0)], 1)

    def test_05_noncontact_sharp_law_and_two_actual_gap5_preimages(self) -> None:
        for rank in range(11):
            fiber = branch.noncontact_sharp_family(rank, False)
            self.assertEqual(fiber["complete_noncontact_fiber_size"],
                             branch.noncontact_maximum(rank))
            self.assertLessEqual(len(fiber["gap_five_preimages"]), 2)
        fiber = branch.noncontact_sharp_family(4, False)
        self.assertEqual(fiber["heavy_starts"], [2, 6, 10, 14])
        self.assertEqual([row["size"] for row in fiber["gap_five_preimages"]], [3, 1])
        for preimage in fiber["gap_five_preimages"]:
            actual5 = gap5.gap5_fiber_from_key(18, preimage["area"], preimage["signature"], False)
            self.assertEqual(actual5["heavy_starts"], preimage["heavy_starts"])
            self.assertEqual(actual5["complete_actual_fiber_size"], preimage["size"])

    def test_06_low_rank_extrema_and_initial_values(self) -> None:
        rows = branch.low_rank_extrema(True)
        self.assertEqual(rows, self.result["selected_examples"]["low_rank_extrema"])
        self.assertEqual([row["complete_unrestricted_fiber_size"] for row in rows], [2, 3, 4])
        self.assertEqual([branch.global_maximum(rank) for rank in range(8)],
                         [2, 3, 4, 5, 7, 10, 15, 21])
        self.assertEqual([branch.noncontact_maximum(rank) for rank in range(6)],
                         [1, 2, 2, 3, 4, 5])

    def test_07_minimal_order_fourteen_rank_four_counterexample(self) -> None:
        fiber = branch.external_family(4, True, True)
        summary = branch.summarize_global_fiber(fiber, True)
        saved = self.result["selected_examples"]["minimal_counterexample"]
        for key in summary:
            self.assertEqual(summary[key], saved[key])
        self.assertEqual(fiber["complete_unrestricted_fiber_size"], 7)
        self.assertEqual((fiber["contact_size"], fiber["noncontact_size"]), (7, 0))
        self.assertEqual(fiber["sharp_global_bound"], 7)
        self.assertEqual(branch.old_conjectured_maximum(4), 6)
        labels = collections.Counter(residual.fast_skeleton(member["word"])["label"]
                                     for member in fiber["contact"]["members"])
        self.assertEqual(labels, {"N(2,1)+N(2,1)": 3, "N(2,1,2,1)": 2,
                                  "N(2,1)+T(2,1)": 2})
        for row in self.result["finite_model_census"]:
            if row["order"] < 14:
                self.assertEqual(row["old_conjecture_violations"], [])

    def test_08_double_hub_external_family(self) -> None:
        for rank in range(3, 9):
            fiber = branch.external_family(rank, False, False)
            self.assertEqual(fiber["complete_unrestricted_fiber_size"], 2 * rank - 1)
            self.assertEqual(fiber["external_zero_rows"], [3])
            self.assertEqual(fiber["noncontact_size"], 0)
            self.assertEqual(len(fiber["contact"]["internal_candidates"]), rank - 1)
        self.assertEqual(branch.external_family(3, True, True)["complete_unrestricted_fiber_size"], 5)

    def test_09_periodic_unrestricted_extrema_and_crossover(self) -> None:
        for rank in (3, 5, 6, 7):
            fiber = branch.periodic_family(rank, False)
            self.assertEqual(fiber["complete_unrestricted_fiber_size"], math.comb(rank, 2))
            self.assertEqual(fiber["noncontact_size"], 0)
        for rank in range(3, 101):
            self.assertEqual(branch.global_maximum(rank),
                             max(rank + 2, 2 * rank - 1, math.comb(rank, 2)))
            self.assertEqual(branch.global_maximum(rank) == math.comb(rank, 2), rank >= 5)

    def test_10_high_rank_replays_do_not_fake_complete_enumeration(self) -> None:
        saved = {row["rank"]: row for row in self.result["formula_replays"]}
        for rank in (10, 25, 100, 1000):
            row = branch.formula_replay(rank)
            self.assertEqual(row, saved[rank])
            self.assertFalse(row["complete_extremal_fibers_enumerated"])
            self.assertTrue(row["arbitrary_rank_loss_constructions_checked"])
        self.assertEqual(saved[1000]["global_maximum"], 499500)
        self.assertEqual(saved[1000]["periodic_contact_term"], 499500)
        self.assertEqual(saved[1000]["double_hub_external_term"], 1999)

    def test_11_selected_examples_and_noncontact_summary(self) -> None:
        selected = branch.selected_examples()
        self.assertEqual(selected, self.result["selected_examples"])
        self.assertEqual(selected["periodic_rank_five_unrestricted_extremum"]
                         ["complete_unrestricted_fiber_size"], 10)
        self.assertEqual(selected["noncontact_rank_four_sharp_fiber"]
                         ["complete_noncontact_fiber_size"], 4)
        self.assertTrue(selected["minimal_counterexample"]["minimal_counterexample_to_old_conjecture"])

    def test_12_four_end_byte_identity(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_gap_six_global_multiplicity"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gap_six_global_multiplicity"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_13_no_overwrite_tamper_rejection_and_registry(self) -> None:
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
        self.assertTrue(registry["snapshot"]["second_independent_model_classified"])
        self.assertTrue(registry["snapshot"]["second_independent_model_migration_completed"])
        self.assertTrue(registry["snapshot"]["all_gap_six_cross_order_maximum_classified"])
        self.assertTrue(registry["snapshot"]["noncontact_gap_six_sharp_maximum_classified"])
        self.assertFalse(registry["snapshot"]["arbitrary_gap_closed_form_multiplicities_classified"])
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
                        EXPECTED_WITNESS_SHA256 if index <= 41 else
                        "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592" if index <= 45 else
                        "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c" if index <= 49 else
                        "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6" if index <= 53 else
                        "f287e4568f9684bf08696dfaf2538d635ede3ed44f48d89565d6c04194b79790" if index <= 57 else
                        "5e5968b30953fe98f8412d4511d36896d2bb815e03c317a8a240978aebd470c8" if index <= 61 else
                        "4976be493093b89479ce7ccd6018662507d894a0adb213557176a703bd941458" if index <= 64 else
                        "30a17984cfedceb04e2579583d8ffeca30fe1f132291f4ff119a1fad5ef15c88" if index <= 67 else
                        "0b22d1b48c05e79da0383c3d524606c119dc5ef5f61070a85445a1dbd2f1aba0" if index <= 70 else
                        "6a69553a3cd22b9a5b20968a0280dfa9a7fada91344bc41dd27d6e504d6dcfcd" if index <= 73 else
                            "b228c75b94b85f232dc69f6300728ebc3bab6dfd7459c7586f0ac6563e3d808d" if index <= 76 else
                                "bb9622a02a8140be4e085a055d8d3b44ea75c5c0e2e3aadcc81d5b929eece7d7" if index <= 79 else
                                    "10b6b2d5dbcc43f3b2cf60420e4f45e0f70bdb26e701c9217e88234e2f1c5fc7" if index <= 82 else "cb1dbf6823ff85b2278799f41d4ad751599dd40805eb6e46497f93af3e77dd08" if index <= 85 else ROUND21_WITNESS_SHA256 if index <= 88 else ROUND22_WITNESS_SHA256 if index <= 89 else ROUND23_WITNESS_SHA256 if index <= 90 else ROUND24_WITNESS_SHA256 if index <= 92 else ROUND25_WITNESS_SHA256 if index <= 94 else "5a3bf35726e0c7147cc86e54b774adda34d35f8ca19a8e08a043323f62127568" if index <= 96 else "fd573aaba131adaaf208fe43300c4763c18b169f961fed8ee9e8f7e042a8bdb4" if index <= 98 else "2028c03605edf1e32eaf6991d73598ebe69424725c6c68af0afdb9f0a4236c67" if index <= 100 else "87c4c0bd489919bd267dbbee3f5a3db3f523f45ae3c8fb63e70ed985be895f04" if index <= 102 else "494150db07d5c8765df448dfe9653fd3886fe772371968f3c25fc70dea6911c2" if index <= 104 else "fb18b21d502bf4957ad88d25aba07ae015970962e3a79aca39d33a4d05dfa093" if index <= 105 else "48e2a295d569a21a4521f0c97a7027af47fa4b2270b129fdd23c44eb33e59ca5" if index <= 106 else "85c8d7a88c4fc57284024abe7a6c1679c795bd640598f2b3d5d0796f7f1846cc" if index <= 107 else "1d70021351e90d610481bc1b3b9c80971ae9c8aba63a0904abfdf1af482504b9" if index <= 109 else "56b518bfe533f13b756bbb45297f4e323310345fbbd679d178ec34542f85bdc5" if index <= 111 else "afb3c38a3ca36fb61b843b5ba696c6ff2e1ae72c2cad0619b82be833828cd00d" if index <= 113 else "ea88e3084f6f1b0801f7f171e4c4cb563ccf1bcd730c4d5670e6a6b5f1178933" if index <= 116 else "a451cc94e6ce50023faa5b147b2082513ef18ce1735a76ab2cb337321f86fd08" if index <= 118 else "2e7fe22f68f66502a3c8962bad2300110c8d8925e9f13528ad27b78dd3cd1e22" if index <= 120 else "1671a4aff8cac135034019f8c4c9f8904cb04b0d4ab4644aaf940bc0e4db3346" if index <= 122 else "132ce2cf3d3a0a3e6e8cda82131df7e22dcfbaa51495ac3bed83ef385e7f55b9" if index <= 124 else "80d5ae5bd3843eed3432ad0ab25f7d21cef34f7d49666338ef3673e5247370a3" if index <= 126 else "4206efe30163c298934b46bb1a25bb9c75ffc299f90ee0baefc7584a6d55dd59" if index <= 128 else "f7143b04623cc3ced66c8e56b142566354c94050b3c41f4678810b84b8e0a3af" if index <= 130 else "9c07be33ee04abd58185ce7435e07d0551bca34e983d29299e5c110f0c75807c" if index <= 132 else "3ab9aed05ab11116dd177453b25555a72ce14300b85c797ef9c70a3d2f6172c8" if index <= 134 else "1d12b67f86ebc22f63e7bed58cfdfdb3c7bc88ddea57615aa9062792b93b89e2" if index <= 136 else "4ad4917d654254053a4f73e58a301ad39afede1f77b0ee4f16659659e0af8479" if index <= 138 else "2eac1683f53d63d7b16b944364d6d7f5e14d02bc204338f647d6c1dc7d507f53" if index <= 140 else "485ae972b0d9172b3b8f5c186761da4176fd73ffa90923802fbdd67cd277d153" if index <= 142 else "d0523268adbafd6a95f1f8bddec604da670b94f35d3fe2708bcd9959161f5389" if index <= 144 else "d88e5c460a1f0fd4317e9d7d67e96f55e205f0d34472ba9f7caba2fd11a0d22f" if index <= 146 else "8445a5c189685232ea760682aeda36d281f7ba09e3a1743a483dfe1cc13b9c4a" if index <= 148 else "75da8a36262f7545ece625ffd2025759859c787cc74724827a8805fe0e67603f" if index <= 150 else "d6949e4cbfef8ac7189a5319a053303460e54b7dbbdab97bc2c504fdce4d3758" if index <= 152 else "520fb83f09c585c082a926b112bddad389fa0f7ad751997ea689b15f6db0de3b" if index <= 154 else "5d857da37928b40166f26a3d53fed0da2316a0e5277ef1de2e0f0304920b3508" if index <= 156 else "af0ac8586e757bf327e0da7cd41c317de8f4cda8e624bf5cfcb2e27980173701" if index <= 158 else "2517501bee2fc73eceed25c01655925f4fac443aff5c9f211778857ecfb3535e" if index <= 160 else "36c56fa3f48b66a0253fafab9f79cb2549b474e90a3032802758022d910b45ec" if index <= 162 else "50a3751fcf488e892cea2ced043f20c6fa35fe7b90318539dca9bd90b1ead8fb" if index <= 164 else "83d06cb7dcb5428dd55fb8411684229c41540198b02633e6f9a76d5ed134a018" if index <= 166 else "ab96dde2f54840ff107319e192f8a9760e077090a258a0073acca60a3ef893e9" if index <= 168 else "843e159a5ab563456a3047766bfb47cdf6d1bf996b3a45e4a951e9b56aa8bdaf" if index <= 171 else "64fa1083daba3fff1113795ba5a71221c56d1ad41fab6dd9bb593c43c2e516ef" if index <= 173 else "21bbb8f18d6e1c05b70e315db642306d73a5daf2c24fa2b612193817cce0dd7d" if index <= 175 else "53c3dda3f22ac8b29f5161470deae8f92b45cc4dbd64fc12b0adcb9512dda8bb" if index <= 177 else "09e34ae69dfe4e7caebd91b11a55c3f6bd05dd041238e65798efb3b027d3f7d2" if index <= 179 else "02e275e1c4e66fa2c93faa2a24b90928f53d23bda16c5f5b6c755d8051272135" if index <= 181 else "a0253e777b6975c16263e6b3e19bfa4816035a40f73d489934da5c31ac10cb62" if index <= 183 else "6560d02e3adde5ff48d618a3b130d07477aef02664b06bdc095fca21bb23f254" if index <= 185 else "074b302792ff70c02329d3ecbdc1d89979ade58f3c17c23ebb7503eeb5da3c73" if index <= 187 else "42ea0c37092a2e63210c42961db0e74b171883eb2d155a3f9e874ce228c5a5ea" if index <= 189 else "07fe3c69a49e999652281d4546a7a31eba29f8666b3c17c754b20c29dc6d9285" if index <= 191 else "cab62258c6e6cc2cf4b492ab8355a2847c836c889f22c326ca6a7922920340f5" if index <= 193 else "46ae9068cabd8e5aa55f331ead374f21d27a001cff8f75125c9987c5f8d931a3" if index <= 195 else "65387189390cd08e6346a4fd262a593f8dd9bd58920eb18e5febf6d83cc98aae" if index <= 197 else "008144ee736242d7e686c310ee43707715651324f8891cb76cf0e54676d8b61a" if index <= 199 else "4cab8bb23410e6fbd5446eeb0f6b2ab472a2d85e186bc325ad42343e407ca113" if index <= 201 else "04857a1067a88bd98ff40adb506d0f11318f6878741ed798f70f16d1aa69f955" if index <= 203 else "e70ceb579bc1617c995046729e2ffe855a9d898589d4fcf48314dc297b15a715" if index <= 205 else "4d0f88f147c33813f1c3d93767ee301e3371049a2c94ef6378d1d8c0e1d114ce" if index <= 207 else "f0a64d4810d51cf894305e5310efd090ff098ce356574142a4849decf723c622" if index <= 209 else "688b7e45019f5469e2a694fa112c5f658b67acd34b9a5d28751cd43500b1123d" if index <= 211 else "2163e16c31307dc9e95fa5bce8e77e8cbf8f05fa84e999ddd39c5a1b34516c3f" if index <= 213 else "ba3827278aa3ff4f5383f5ed890026e2b7c27e47b18d7029e0570e3bf89de62f" if index <= 215 else "e2955a1011b60edb67ac5f684367faee234b84433ae1bf5b991d788c0af5f494" if index <= 217 else "dea4181288d0b4353729348326b0b67d0d598a39d1149f57f4f3d7be7d98a98c" if index <= 219 else "9f9f7043c34855952c624b64235eaf40a440c511515112722ee88f282c388a9c" if index <= 221 else "7660009568ff82d7c8ce613ad899f028604506633515a144852b8b763b10f0c5" if index <= 223 else "710d5aedf0f593698ad84b105639ac14e4ae15c71de772bc020b70cb3463b010" if index <= 225 else "bc629a82f0aa15ceda840f0067aa332183cfa10a81ad2684490ca1955a1317c6" if index <= 227 else "707bf0d9c4e1d705eba2de7d40d9fe3cbe489bb2f365907ba6d8ffa463ff8890" if index <= 229 else "2e8e05ef12454d741c7059be66f9d10e6d4ccfd59089b0432455de90a0bec140" if index <= 231 else "0dd6d79e3b23f3d1d47a5adf3fe35d16b74adecc29de6f3f9ad35126e898bf06" if index <= 233 else "81bc853987df3c7b4b1ae4c162f35fef1d9a3258c1c29a685e6d1c8d0bd5702e" if index <= 235 else "9ebadd94d3f0fb4e73aa5af6371aa57e849041d7a5f80379cb9114e7aca8caa8" if index <= 237 else "6a2eece172e7f663aca764c488247161f00dd2540f2a2a2be888db249e2a3dc1" if index <= 239 else "3597af436c7897698711cd26cc60d63502bd9f9d8ec0f536825da874886120f9" if index <= 241 else "649c65a31aaf42fb1eb70ff829b86360664a857c083c8c567c75e47e971beed7" if index <= 243 else "a2a053d93055b2bacfa00ef616063f67155df4c1c0f29e62fcf8298be519276f" if index <= 245 else "97c464d04aea85389ace26369d3cf7fc103334d3950135059c83b5682520b022" if index <= 247 else "a1d89be6a60e36afd0fa06c0e1c28afa3cd584863782af1e378c019c3453d871" if index <= 249 else "c5508ef278d175a369b3e0a065083803d2f57760515d39b770d96e595124e4f3" if index <= 251 else "c643226c63da0fe5fc27fc5c27994b2a058a6a870167a57ce4adcd84fde86e90" if index <= 253 else "44a04e193ce3e8ecb1d2ea0b135484bd5009edc53a37a274b631e6393c6d0aa1" if index <= 255 else "cfebdc140fe0d2863bf46fdaede1994e2e2daac38c65e6aaaf419ca27a5ecca9" if index <= 257 else "93bc9c0e23c4f90a6b5fa7f7fd8665b304420c5826f69e38a1f72089aed71a71" if index <= 259 else "d9101461a1ba34a7a47d723608dde6bf6d4bf66d281c059639f6933c4a087b0d" if index <= 261 else "942cc2b431adfe1afa20fd4dbcf406dc04daa8fd10ca0f8946b972166e5046df" if index <= 263 else "acd4d7832d8622cf46ee961bdeb0b9198f9ce33952be17bf2c10200bf88abb1e" if index <= 265 else "c8142080800623db05e879a82285662dcf4f07fe1b9cb70128e1ef8268ef4426" if index <= 267 else "e19aa424ebda1a212a3326bb17880b6ed9c480ed1d5a7d534df83018b81a9f7a" if index <= 269 else "d81c57386b09eb3f40c5e336597696eaef9b53af5a2f8d19430468126146de9c" if index <= 271 else "5c92e4c234ce13067f7f2dfa6236627307c73c265322f7cd0165c6e83e765bed" if index <= 273 else "8873fcc3dd4894fa4735600fbf3a0e6c55942a8e156e3bfc9d96d97e36a9c246" if index <= 275 else "919b593f4dc4b018feb5aeed6d6c9689055f5b542a6047969c93a2771c8155d5" if index <= 277 else "eb66e0c990ebc64f49a9fc2a94baf7be08d34d60072b963c717277b4a6a9085e" if index <= 279 else "f33ad311293cc295348a42d824dccf0dd1143a8a271c4b82e9ab3a520089814b")
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)

    def test_14_frozen_identities_documents_ast_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), EXPECTED_ROOT_README_SHA256)
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_periodic_run_tiles.py", ROUND6_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第006轮周期run瓦片验证.py", ROUND6_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-periodic-run-tiles.json", ROUND6_WITNESS_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))
        theorem = ROOT / "文档" / "分支01" / "定理" / "gap六非接触双射与全局尖锐重数.md"
        thought = ROOT / "思维过程" / "分支01" / "第007轮-2026-12-11.md"
        self.assertTrue(theorem.is_file())
        self.assertTrue(thought.is_file())
        ast.parse(MODULE.read_text(encoding="utf-8"))
        ast.parse(INDEPENDENT.read_text(encoding="utf-8"))
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("ortools", combined)
        self.assertNotIn("data/polynomials", combined)
        self.assertNotIn("saved_target_compared\": True", combined)
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("open(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
