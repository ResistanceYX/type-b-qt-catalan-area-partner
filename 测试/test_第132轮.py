#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_overflow_frozen_cohort_curvature as afc
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti
from typeb.rowmotion import area_four_overflow_vertical_curvature as aov
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区cohort曲率冻结.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区cohort曲率冻结有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区cohort曲率冻结验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_frozen_cohort_curvature.py"
HASH = "79db930642ef4af47ee018296b8672af7d9c48a7071f50e51121a20e34bd4f54"
AUDIT_HASH = "cfc82b297442780df5f7b8ee34c2c9af04322959fa0de1bcfb81cd6ee2575db3"
OLD_WITNESSES = {
    "面积四越区纵向曲率输运.json": "2d7ae6b10440e60a256d6d4b70a439617c9b75c35e09f8cf0fdceca6d696d5a2",
    "面积四越区纵向曲率输运有限审计.json": "7222a6a87d1cf0a1af9f4f32dcd11a4fdba2d85116459ddedbf108096188db07",
    "面积四越区纤维均匀轨道输运.json": "fbfadda9f9ed37ef142d66c19f30b0e3208d0f8688b3571e51b17bdb3402b238",
    "面积四越区纤维均匀轨道输运有限审计.json": "945f2e5396f20a13ae36c7f5b54a059aa9f441cfb4e33c17cb49cf8c1b56545d",
    "面积四越区均匀轨道输运.json": "40fc3b763d9de7c93c52f7c2a2c4c0469fdb8f332072038362b8bc9c8e36b971",
    "面积四越区均匀轨道输运有限审计.json": "1d11d84d59e1f798d4dc8a85ce0b6e40d69bdbfbb071935e7ca8ec7d307f1900",
    "面积四越区常单位缺陷.json": "1ef1e2ef88b27c541b69ff1d627ae7103e5c29f787683ec06bf68379e5035c47",
    "面积四越区常单位缺陷有限审计.json": "ebdc1ca71e31114f0181a3b24cb886291e7120f44f8e3b9c8ba099772efc7b1e",
    "面积四越区三角域积分.json": "938a94d71cc61a7c4b7d38adcc6717b5332e98b3ea9b7de25cfa1fdb9ab0b6e0",
    "面积四越区联合寄存器.json": "19e7bc0d0e2bde8582fd5af4fb93ffdd7895f93b8621901850ee1515fc7783c4",
    "面积四越区任意年龄函数.json": "344dfd81457f05f40eed978cdc26025248bef5b056c6d39be07183db0d1277d0",
    "面积四越区年龄曲率.json": "a65bff26648b2e53f2a7e5679883397fce628ef23e0c95bac99889b7c73276c5",
    "面积四越区年龄斜率.json": "70090a3776904c8f9a8891872e22c86393eff897fee647dec783b3e2a44b3530",
    "面积四越区寄存器可分性.json": "edb0730f8b1ebb4b65286397ad039e58301a30888455a1db336dc108ce7ed8fb",
    "面积四浅层越区窗口.json": "e099f00838c61e5346c3832a25b6a4e0991d833771fc82b04ead20c79d9712a7",
    "面积四深层秩解码.json": "d8ba2fdfa3d6ea6843e64fec1d8bd9dc7c3238bc01ba4632cde7b24b355e5996",
    "面积四局部行几何.json": "c2e00289e9c6385c97cb02766b9d2bbe873406c067d55ed37bf405afb119900c",
    "面积四全覆盖分配积压.json": "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def independent_layers(z: int, u: tuple[int, ...], w: tuple[int, ...],
                       c: tuple[int, ...]) -> list[int]:
    if z == 0:
        return [u[0]]
    result = [u[z], u[z] + w[z - 1]]
    for x in range(1, z):
        result.append(2*result[x] - result[x - 1] + c[x - 1])
    return result


def run_replay(main: Path = WITNESS, audit: Path = AUDIT, *, optimized: bool = False,
               hashes: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(main), "--audit-witness", str(audit)]
    if hashes:
        command += ["--sha256", HASH, "--audit-sha256", AUDIT_HASH]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round132Tests(unittest.TestCase):
    def test_01_frozen_hashes_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 3884)
        self.assertEqual(AUDIT.stat().st_size, 9787)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        main = json.loads(WITNESS.read_text(encoding="utf-8"))
        audit = json.loads(AUDIT.read_text(encoding="utf-8"))
        self.assertEqual(main["metadata"]["round"], 132)
        self.assertFalse(main["metadata"]["construction_reads_target_coefficients"])
        self.assertTrue(main["metadata"]["signature_presentation_is_if_and_only_if"])
        self.assertTrue(audit["metadata"]["finite_completion_constructed_through_order_8"])
        self.assertFalse(audit["metadata"]["completion_beyond_order8_constructed"])
        self.assertFalse(audit["metadata"]["original_problem_solved"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT/"见证"/"行运动"/name), expected, name)

    def test_02_domain_cohorts_and_actual_path_bijection(self) -> None:
        total = cohorts = 0
        for n in range(4, 13):
            formula = aors.overflow_records(n)
            actual = aors.overflow_records(n, direct=True)
            self.assertEqual([(r["pair_i"], r["pair_j"], r["age"]) for r in formula],
                             [(r["pair_i"], r["pair_j"], r["age"]) for r in actual])
            groups = {}
            for row in actual:
                self.assertEqual(research.area(row["path_word"]), 4)
                partition = asf.cross_pair_target(n, row["pair_i"], row["pair_j"])
                self.assertEqual(gsp.root_filter_partition(n, row["path_word"]), partition)
                self.assertEqual(gsp.path_from_partition(n, partition), row["path_word"])
                groups.setdefault(row["age"], []).append(row)
            for age, group in groups.items():
                coords = [(r["pair_i"], r["pair_j"]) for r in sorted(group, key=lambda r:r["pair_i"])]
                self.assertEqual(coords, aov.cohort_coordinates(n, age))
                cohorts += 1
            total += len(actual)
        self.assertEqual(total, 131)
        self.assertGreater(cohorts, 20)

    def test_03_signature_formulas_and_independent_reconstruction(self) -> None:
        checked = 0
        for age in range(9):
            r = aov.anchor(age)
            for Z in range(16):
                sig = afc.cohort_signature(age, Z)
                u = tuple(2*r+1+z-aov.demo_A(0,age)-aov.demo_B(z,age) for z in range(Z+1))
                w = tuple(1-(aov.demo_A(1,age)-aov.demo_A(0,age))-aov.demo_D(z,age)
                          for z in range(1,Z+1))
                c = tuple(-(aov.demo_A(x+1,age)-2*aov.demo_A(x,age)+aov.demo_A(x-1,age))
                          for x in range(1,Z))
                self.assertEqual(sig, {"u":u,"w":w,"c":c})
                for z in range(Z+1):
                    expected = independent_layers(z,u,w,c)
                    self.assertEqual(afc.layers_from_signature(age,z,sig), expected)
                    self.assertEqual(expected, aov.cohort_layers_z(age,z))
                    self.assertEqual(afc.second_differences(expected), list(c[:max(0,z-1)]))
                    checked += 1
        self.assertGreater(checked, 1000)

    def test_04_canonical_gauge_recovers_the_same_H(self) -> None:
        positions = 0
        for age in range(9):
            Z = 14
            sig = afc.cohort_signature(age,Z)
            tables = afc.tables_from_signature(age,sig)
            self.assertEqual(afc.signature_from_tables(age,tables),sig)
            a0 = aov.demo_A(0,age); slope = aov.demo_A(1,age)-a0
            for z in range(Z+1):
                for x in range(z+1):
                    self.assertEqual(tables["A"][x],aov.demo_A(x,age)-a0-x*slope)
                    self.assertEqual(tables["B"][z],aov.demo_B(z,age)+a0)
                    self.assertEqual(tables["D"][z],0 if z==0 else aov.demo_D(z,age)+slope)
                    self.assertEqual(afc.canonical_H(x,z,age,sig),
                                     aov.demo_A(x,age)+aov.demo_B(z,age)+x*aov.demo_D(z,age))
                    positions += 1
        self.assertEqual(positions,1080)

    def test_05_every_prescribed_signature_gives_vertical_curvature(self) -> None:
        signatures = [afc.prescribed_signature_example()]
        for Z in range(1,9):
            signatures.append({"u":tuple(2*z-3 for z in range(Z+1)),
                               "w":tuple((z%5)-2 for z in range(1,Z+1)),
                               "c":tuple((3*x)%7-3 for x in range(1,Z))})
        for sig in signatures:
            tables = afc.tables_from_signature(0,sig)
            self.assertEqual(afc.signature_from_tables(0,tables),sig)
            Z = len(sig["u"])-1
            def H(i: int,j: int,age: int) -> int:
                self.assertEqual(age,0)
                x,z = i-2,j-3
                return tables["A"][x]+tables["B"][z]+x*tables["D"][z]
            for z in range(1,Z):
                expected = tables["D"][z+1]-tables["D"][z]
                for x in range(z):
                    self.assertEqual(aoti.unit_defect(H,2+x,3+z,0),expected)
            for z in range(Z+1):
                observed = afc.layers_from_signature(0,z,sig)
                self.assertEqual(observed,[i+j-H(i,j,0) for i,j in aov.cohort_coordinates(4+z,0)])


    def test_06_frozen_curvature_prefixes_and_boundary_transport(self) -> None:
        transitions = births = frozen = 0
        for age in range(10):
            for z in range(1,21):
                sig = afc.cohort_signature(age,z)
                old_sig = afc.cohort_signature(age,z-1)
                layers = aov.cohort_layers_z(age,z)
                previous = aov.cohort_layers_z(age,z-1)
                beta = 1+aov.demo_B(z-1,age)-aov.demo_B(z,age)
                rho = aov.demo_D(z,age)-aov.demo_D(z-1,age)
                self.assertEqual([layers[x]-previous[x] for x in range(z)],
                                 [beta-x*rho for x in range(z)])
                self.assertEqual(sig["u"][z]-old_sig["u"][z-1],beta)
                self.assertEqual(sig["c"][:len(old_sig["c"])],old_sig["c"])
                old_seconds = afc.second_differences(previous)
                new_seconds = afc.second_differences(layers)
                self.assertEqual(new_seconds[:len(old_seconds)],old_seconds)
                if z >= 2:
                    self.assertEqual(sig["w"][z-1]-old_sig["w"][z-2],-rho)
                    self.assertEqual(len(new_seconds),len(old_seconds)+1)
                    births += 1
                frozen += len(old_seconds); transitions += 1
        self.assertEqual((transitions,births),(200,190))
        self.assertGreater(frozen,1000)

    def test_07_two_boundary_values_and_curvatures_determine_every_tail(self) -> None:
        for age in range(6):
            sig = afc.cohort_signature(age,18)
            for z in range(2,19):
                layers = afc.layers_from_signature(age,z,sig)
                for x in range(1,z):
                    self.assertEqual(layers[x+1],
                                     2*layers[x]-layers[x-1]+sig["c"][x-1])
                changed = dict(sig)
                values = list(sig["c"]); values[z-2] += 5
                changed["c"] = tuple(values)
                altered = afc.layers_from_signature(age,z,changed)
                self.assertEqual(altered[:z],layers[:z])
                self.assertEqual(altered[z],layers[z]+5)

    def test_08_window_compression_and_main_counts(self) -> None:
        window = afc.window_certificate()
        self.assertEqual(window["triangular_positions_checked"],728)
        self.assertEqual(window["signature_scalars_checked"],288)
        self.assertEqual(window["signature_scalars_per_age_at_Z12"],36)
        self.assertEqual(window["triangular_positions_per_age_at_Z12"],91)
        self.assertEqual(window["arbitrary_prescribed_cohorts"][-1],[7,9,13,14,20])
        shape = afc.frozen_shape_certificate()
        self.assertEqual(shape["formula_cohort_rows"],897)
        self.assertEqual(shape["cohort_transitions_checked"],867)
        self.assertEqual(shape["formula_overflow_positions"],18271)
        self.assertEqual(shape["second_difference_values_checked"],16507)
        self.assertEqual(shape["old_frozen_values_checked_across_transitions"],15669)
        self.assertEqual(shape["new_birth_curvatures_checked"],838)
        self.assertEqual(shape["demo_signature_through_order6_age0"],
                         {"u":[5,5,7],"w":[1,1],"c":[-2]})

    def test_09_explicit_order8_completion_and_round131_prefix(self) -> None:
        completion = afc.explicit_frozen_completion()
        afc.validate_completion(completion)
        old = aov.explicit_vertical_completion()
        for age in range(3):
            for name in ("A","B","D"):
                self.assertEqual(completion[age][name][:len(old[age][name])],old[age][name])
        audit = afc.build_saved_target_audit()
        self.assertEqual(audit["total_actual_paths"],32)
        self.assertEqual(audit["path_counts_by_order"],
                         {"4":1,"5":3,"6":6,"7":9,"8":13})
        for n in range(4,9):
            rows = afc.audit_assignment_rows(n,completion)
            self.assertEqual(Counter(r["forced_layer"] for r in rows),
                             Counter(dict(audit["residual_layers"][str(n)])))
        self.assertEqual(len({r["path_word"] for r in audit["low_order_assignments"]}),32)

    def test_10_order8_frozen_shape_and_nonconstant_unit_curvature(self) -> None:
        audit = afc.build_saved_target_audit()
        layers = audit["cohort_certificate"]["layers_by_order_and_age"]
        self.assertEqual(layers["8:0"],[7,8,9,10,11])
        self.assertEqual(layers["8:1"],[9,9,10,11])
        self.assertEqual(layers["8:2"],[7,9,9])
        self.assertEqual(layers["8:3"],[10])
        self.assertEqual(afc.second_differences(layers["7:1"]),[1])
        self.assertEqual(afc.second_differences(layers["8:1"]),[1,0])
        self.assertEqual(afc.second_differences(layers["8:2"]),[-2])
        square = audit["nonconstant_unit_curvature"]
        self.assertEqual(square["old_corner_H_values"],[1,2,-1,1])
        self.assertEqual(square["old_unit_defect"],1)
        self.assertEqual(square["new_corner_H_values"],[-1,1,-1,0])
        self.assertEqual(square["new_unit_defect"],-1)
        self.assertTrue(square["not_the_constant_curvature_round130_subclass"])

    def test_11_main_build_is_target_and_audit_isolated(self) -> None:
        with mock.patch.object(afc,"build_saved_target_audit",side_effect=AssertionError("audit called")) as audit_call, \
             mock.patch.object(aojr,"saved_target_audit",side_effect=AssertionError("target called")) as target_call:
            result = afc.build_analysis()
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertFalse(result["metadata"]["finite_saved_target_audit_in_main_witness"])
        audit_call.assert_not_called(); target_call.assert_not_called()

    def test_12_deterministic_field_and_byte_reconstruction(self) -> None:
        main = afc.build_analysis(); audit = afc.build_saved_target_audit()
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")),main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")),audit)
        self.assertEqual(WITNESS.read_bytes(),serialized(main))
        self.assertEqual(AUDIT.read_bytes(),serialized(audit))

    def test_13_tamper_hash_mismatch_and_no_overwrite(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); bad = root/"bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_overflow_positions"] += 1
            bad.write_text(json.dumps(raw,ensure_ascii=False),encoding="utf-8")
            with self.assertRaises(afc.VerificationError):
                afc.verify_witness(bad)
            with self.assertRaises(afc.VerificationError):
                afc.write_new({},bad)
            rejected = run_replay(bad,AUDIT,hashes=False)
            self.assertNotEqual(rejected.returncode,0)
            self.assertIn("replay failed",rejected.stderr)
            mismatch = run_replay(WITNESS,AUDIT,hashes=False)
            self.assertEqual(mismatch.returncode,0,mismatch.stderr)

    def test_14_optimized_refusal_dual_replay_and_exhaustion(self) -> None:
        env = os.environ.copy(); env["PYTHONPATH"] = str(ROOT/"src")
        refused = subprocess.run([sys.executable,"-O","-m",
                                  "typeb.rowmotion.area_four_overflow_frozen_cohort_curvature","--verify"],
                                 cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode,0)
        for optimized in (False,True):
            result = run_replay(optimized=optimized)
            self.assertEqual(result.returncode,0,result.stderr)
            output = json.loads(result.stdout)
            self.assertTrue(output["field_identical"] and output["byte_identical"])
            self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
            self.assertEqual(output["finite_audit_paths_per_completion"],32)
            self.assertEqual(output["successive_unit_defects"],[1,-1])
            self.assertEqual(output["exhaustive_actual_path_crosscheck"]["actual_overflow_paths_checked"],32)
            self.assertTrue(output["exhaustive_actual_path_crosscheck"]["all_type_B_Dyck_words_enumerated"])

    def test_15_invalid_inputs_ast_json_types_no_solver_and_documentation(self) -> None:
        invalid = [lambda: afc.cohort_signature(0,-1),
                   lambda: afc.layers_from_signature(0,0,{"u":(),"w":(),"c":()}),
                   lambda: afc.tables_from_signature(0,{"u":(1,2),"w":(),"c":()}),
                   lambda: afc.canonical_H(2,1,0,afc.cohort_signature(0,2)),
                   lambda: afc.validate_completion({})]
        for call in invalid:
            with self.assertRaises(ValueError): call()
        for path in (MODULE,VERIFIER,Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8")); imported = set()
            for node in ast.walk(tree):
                if isinstance(node,ast.Import): imported.update(alias.name for alias in node.names)
                elif isinstance(node,ast.ImportFrom) and node.module: imported.add(node.module)
            self.assertFalse(any(name.startswith(("scipy","z3","ortools","pulp")) for name in imported))
        def check(value) -> None:
            if isinstance(value,dict):
                for item in value.values(): check(item)
            elif isinstance(value,list):
                for item in value: check(item)
            else: self.assertNotIsInstance(value,float)
        check(json.loads(WITNESS.read_text(encoding="utf-8")))
        check(json.loads(AUDIT.read_text(encoding="utf-8")))
        theorem = (ROOT/"文档"/"定理"/"面积四越区cohort曲率冻结.md").read_text(encoding="utf-8")
        log = (ROOT/"思维过程"/"第132轮-2026-12-04.md").read_text(encoding="utf-8")
        readme = (ROOT/"README.md").read_text(encoding="utf-8")
        outcomes = (ROOT/"成果.md").read_text(encoding="utf-8")
        reproduction = (ROOT/"文档"/"复现.md").read_text(encoding="utf-8")
        registry = (ROOT/"主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("定理138.1","定理138.2","有限完成138.3","原问题仍未解决",HASH,AUDIT_HASH):
            self.assertIn(phrase,theorem)
        self.assertIn("第145轮",log)
        self.assertIn("当前正式成果到第141轮",readme)
        self.assertIn("第 57—147 节分别记录第 51—141 轮",outcomes)
        self.assertIn("through_round: 141",registry)
        self.assertIn("id: T155",registry)
        self.assertIn("第132轮聚焦验收记录",reproduction)
        self.assertIn("只读面积四越区cohort曲率冻结验证.py",(ROOT/"测试"/"README.md").read_text(encoding="utf-8"))
        self.assertEqual(digest(WITNESS),HASH); self.assertEqual(digest(AUDIT),AUDIT_HASH)
        for name,expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT/"见证"/"行运动"/name),expected,name)


if __name__ == "__main__":
    unittest.main()
