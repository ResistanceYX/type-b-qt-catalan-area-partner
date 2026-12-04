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
from typeb.rowmotion import area_four_overflow_fiber_uniform_transport as a130
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti
from typeb.rowmotion import area_four_overflow_vertical_curvature as aov
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区纵向曲率输运.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区纵向曲率输运有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区纵向曲率输运验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_vertical_curvature.py"
HASH = "2d7ae6b10440e60a256d6d4b70a439617c9b75c35e09f8cf0fdceca6d696d5a2"
AUDIT_HASH = "7222a6a87d1cf0a1af9f4f32dcd11a4fdba2d85116459ddedbf108096188db07"
OLD_WITNESSES = {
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


def independent_A(x: int, age: int) -> int:
    return x*x - (age+1)*x


def independent_B(z: int, age: int) -> int:
    return (age+2)*z-z*z


def independent_D(z: int, age: int) -> int:
    if z == 0:
        return 0
    return (age % 3-1)*(z-1)*(z-2)//2 + ((age+1) % 3-1)*(z-1)


def independent_H(i: int, j: int, age: int) -> int:
    r = max(2, age)
    x, z = i-r, j-r-1
    return independent_A(x,age)+independent_B(z,age)+x*independent_D(z,age)


def independent_layer(n: int, i: int, j: int) -> int:
    return i+j-independent_H(i,j,n-j-1)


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


class Round131Tests(unittest.TestCase):
    def test_01_frozen_hashes_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 6214)
        self.assertEqual(AUDIT.stat().st_size, 6292)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        main = json.loads(WITNESS.read_text(encoding="utf-8"))
        audit = json.loads(AUDIT.read_text(encoding="utf-8"))
        self.assertEqual(main["metadata"]["round"], 131)
        self.assertFalse(main["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(main["metadata"]["original_problem_solved"])
        self.assertTrue(audit["metadata"]["finite_completion_constructed_through_order_7"])
        self.assertFalse(audit["metadata"]["minimum_failure_order_determined"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT/"见证"/"行运动"/name), expected, name)

    def test_02_domain_cohorts_and_actual_path_bijection(self) -> None:
        formula = direct = cohorts = 0
        for n in range(4,13):
            rows = aors.overflow_records(n)
            actual = aors.overflow_records(n,direct=True)
            self.assertEqual([(r["pair_i"],r["pair_j"],r["age"]) for r in rows],
                             [(r["pair_i"],r["pair_j"],r["age"]) for r in actual])
            by_age = {}
            for row in actual:
                self.assertEqual(research.area(row["path_word"]),4)
                partition = asf.cross_pair_target(n,row["pair_i"],row["pair_j"])
                self.assertEqual(gsp.root_filter_partition(n,row["path_word"]),partition)
                self.assertEqual(gsp.path_from_partition(n,partition),row["path_word"])
                by_age.setdefault(row["age"],[]).append(row)
            for age, group in by_age.items():
                coords = [(r["pair_i"],r["pair_j"]) for r in sorted(group,key=lambda r:r["pair_i"])]
                self.assertEqual(coords,aov.cohort_coordinates(n,age))
                cohorts += 1
            formula += len(rows); direct += len(actual)
        self.assertEqual((formula,direct),(131,131))
        self.assertGreater(cohorts,20)

    def test_03_independent_rule_and_canonical_recovery(self) -> None:
        for age in range(8):
            tables = aov.recover_vertical_tables(age,aov.vertical_H,4,7)
            for name,function in (("A",independent_A),("B",independent_B),("D",independent_D)):
                for coordinate,value in tables[name].items():
                    self.assertEqual(value,function(coordinate,age))
            r = max(2,age)
            for x in range(5):
                for z in range(x,8):
                    i,j = r+x,r+1+z
                    self.assertEqual(aov.vertical_H(i,j,age),independent_H(i,j,age))
                    self.assertEqual(aov.vertical_layer(j+age+1,i,j),independent_layer(j+age+1,i,j))
                    normal = aoti.canonical_decomposition(aov.vertical_H,i,j,age)
                    self.assertEqual(normal["A"],independent_A(x,age)-independent_A(0,age)+x*independent_D(x,age))
                    self.assertEqual(normal["B"],independent_A(0,age)+independent_B(z,age))
                    self.assertEqual(normal["M"],x*(independent_D(z,age)-independent_D(x,age)))

    def test_04_unit_and_general_rectangles(self) -> None:
        units = rectangles = nonzero = 0
        for age in range(8):
            r = max(2,age)
            points = [(i,j) for i in range(r,r+5) for j in range(i+1,r+9)]
            for i,j in points:
                corners = ((i,j),(i+1,j),(i,j+1),(i+1,j+1))
                if all(p in points for p in corners):
                    z = j-r-1
                    self.assertEqual(aoti.unit_defect(aov.vertical_H,i,j,age),
                                     independent_D(z+1,age)-independent_D(z,age))
                    units += 1
            for index,(i,j) in enumerate(points):
                for other_i,other_j in points[index+1:]:
                    if not (i<other_i and j<other_j):
                        continue
                    corners = ((i,j),(other_i,j),(i,other_j),(other_i,other_j))
                    if not all(p in points for p in corners):
                        continue
                    defect = aoti.rectangle_defect(aov.vertical_H,i,j,other_i,other_j,age)
                    expected = (other_i-i)*(independent_D(other_j-r-1,age)-independent_D(j-r-1,age))
                    self.assertEqual(defect,expected)
                    rectangles += 1; nonzero += defect != 0
        self.assertEqual((units,rectangles,nonzero),(144,840,829))

    def test_05_cohort_prefix_and_second_differences(self) -> None:
        transitions = positions = 0
        for age in range(8):
            for z in range(1,16):
                previous = aov.cohort_layers_z(age,z-1)
                current = aov.cohort_layers_z(age,z)
                beta = 1+independent_B(z-1,age)-independent_B(z,age)
                rho = independent_D(z,age)-independent_D(z-1,age)
                self.assertEqual([current[x]-previous[x] for x in range(z)],
                                 [beta-x*rho for x in range(z)])
                old = aov.second_differences(previous)
                new = aov.second_differences(current)
                self.assertEqual(new[:len(old)],old)
                self.assertEqual(len(new),len(old)+(z>=2))
                transitions += 1; positions += len(current)
        self.assertEqual(transitions,120)
        self.assertGreater(positions,1000)
        example = json.loads(WITNESS.read_text(encoding="utf-8"))["cohort_certificate"]["first_demo_nonarithmetic_cohort"]
        self.assertEqual(example,{"n":6,"age":0,"layers":[7,8,7],"second_differences":[-2]})

    def test_06_round130_is_constant_curvature_subclass(self) -> None:
        parameters = (3,-1,1,-1)
        K,u,v,gamma = parameters
        r = 2
        alpha,beta,omega = 1-u,1-v,2*r+1-K
        def H(i: int, j: int, age: int) -> int:
            self.assertEqual(age,0)
            x,z = i-r,j-r-1
            return omega+alpha*x+beta*z+gamma*x*z
        tables = aov.recover_vertical_tables(0,H,4,7)
        for x in range(5):
            for z in range(x,8):
                self.assertEqual(H(r+x,r+1+z,0),tables["A"][x]+tables["B"][z]+x*tables["D"][z])
        for z in range(1,7):
            self.assertEqual(aoti.unit_defect(H,r,r+1+z,0),gamma)
        for n in range(4,8):
            expected = a130.cohort_layers(n,0,parameters)
            actual = [i+j-H(i,j,0) for i,j in aov.cohort_coordinates(n,0)]
            self.assertEqual(actual,expected)

    def test_07_orbit_formulas_and_actual_endpoints(self) -> None:
        counts = Counter()
        for n in range(4,16):
            for row in aors.overflow_records(n):
                i,j = row["pair_i"],row["pair_j"]
                for motion in ("i","j","gap"):
                    if motion == "j" and i+1 >= j:
                        continue
                    record = aov.translation_evaluation(motion,n,i,j)
                    end_n,end_i,end_j = record["end_n_i_j"]
                    self.assertEqual(record["end_layer"]-record["start_layer"],
                                     record["numeric_candidate_layer_shift"])
                    if n <= 10:
                        end = aoti.actual_record(end_n,end_i,end_j)
                        self.assertEqual(end["age"],record["age"])
                        self.assertEqual(research.area(end["path_word"]),4)
                    counts[motion] += 1
        self.assertEqual(counts["i"],counts["gap"])
        self.assertGreater(counts["j"],100)
        numeric = [aov.translation_evaluation(m,7,3,6) for m in ("i","j","gap")]
        self.assertEqual([r["numeric_candidate_layer_shift"] for r in numeric],[8,0,10])
        self.assertEqual(numeric[2]["numeric_candidate_layer_shift"],
                         numeric[0]["numeric_candidate_layer_shift"]+
                         numeric[1]["numeric_candidate_layer_shift"]-numeric[0]["vertical_delta"])

    def test_08_explicit_order7_completion_and_unit_defect(self) -> None:
        completion = aov.explicit_vertical_completion()
        aov.validate_completion(completion)
        audit = aov.build_saved_target_audit()
        self.assertEqual(audit["total_actual_paths"],19)
        self.assertEqual(audit["path_counts_by_order"],{"4":1,"5":3,"6":6,"7":9})
        layers = audit["cohort_certificate"]["layers_by_order_and_age"]
        self.assertEqual(layers["7:0"],[6,7,8,9])
        self.assertEqual(layers["7:1"],[8,7,7])
        self.assertEqual(layers["7:2"],[7,8])
        self.assertEqual(aov.second_differences(layers["7:1"]),[1])
        square = audit["actual_nonzero_unit_square"]
        self.assertEqual(square["corner_H_values"],[1,2,-1,1])
        self.assertEqual(square["unit_defect"],1)
        for n in range(4,8):
            rows = aov.audit_assignment_rows(n,completion)
            self.assertEqual(Counter(r["forced_layer"] for r in rows),
                             Counter(dict(audit["residual_layers"][str(n)])))

    def test_09_round130_parity_obstruction_is_bypassed(self) -> None:
        audit = aov.build_saved_target_audit()
        comparison = audit["round130_obstruction_comparison"]
        self.assertEqual(comparison["round130_only_arithmetic_triples_at_first8"],
                         [[8,7,6],[8,8,8]])
        self.assertEqual(comparison["round130_arithmetic_third_would_be"],6)
        self.assertEqual(comparison["new_third_layer_is_supported_7_not_6"],True)
        remainder = Counter({7:3,8:2})
        self.assertFalse(Counter([8,7,6]) <= remainder)
        self.assertFalse(Counter([8,8,8]) <= remainder)
        self.assertTrue(Counter([8,7,7]+[7,8]) == remainder)
        transitions = audit["cohort_certificate"]["transitions"]
        age1 = [r for r in transitions if r["age"] == 1]
        self.assertEqual([r["layers"] for r in age1],[[5,5],[8,7,7]])
        self.assertEqual(age1[-1]["rho_D_minus_previous_D"],1)
        self.assertEqual(age1[-1]["old_prefix_differences"],[3,2])

    def test_10_main_build_is_target_and_audit_isolated(self) -> None:
        with mock.patch.object(aov,"build_saved_target_audit",side_effect=AssertionError("audit called")) as audit_call, \
             mock.patch.object(aojr,"saved_target_audit",side_effect=AssertionError("target called")) as target_call:
            result = aov.build_analysis()
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertFalse(result["metadata"]["finite_saved_target_audit_in_main_witness"])
        audit_call.assert_not_called(); target_call.assert_not_called()

    def test_11_deterministic_field_and_byte_reconstruction(self) -> None:
        main = aov.build_analysis()
        audit = aov.build_saved_target_audit()
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")),main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")),audit)
        self.assertEqual(WITNESS.read_bytes(),serialized(main))
        self.assertEqual(AUDIT.read_bytes(),serialized(audit))

    def test_12_tamper_hash_mismatch_and_no_overwrite(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad_main = root/"bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_overflow_positions"] += 1
            bad_main.write_text(json.dumps(raw,ensure_ascii=False),encoding="utf-8")
            with self.assertRaises(aov.VerificationError):
                aov.verify_witness(bad_main)
            with self.assertRaises(aov.VerificationError):
                aov.write_new({},bad_main)
            result = run_replay(bad_main,AUDIT,hashes=False)
            self.assertNotEqual(result.returncode,0)
            self.assertIn("replay failed",result.stderr)
            mismatch = run_replay(WITNESS,AUDIT,hashes=False)
            self.assertEqual(mismatch.returncode,0,mismatch.stderr)

    def test_13_optimized_refusal_and_dual_mode_replay(self) -> None:
        env = os.environ.copy(); env["PYTHONPATH"] = str(ROOT/"src")
        refused = subprocess.run([sys.executable,"-O","-m",
                                  "typeb.rowmotion.area_four_overflow_vertical_curvature","--verify"],
                                 cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode,0)
        for optimized in (False,True):
            result = run_replay(optimized=optimized)
            self.assertEqual(result.returncode,0,result.stderr)
            output = json.loads(result.stdout)
            self.assertTrue(output["field_identical"] and output["byte_identical"])
            self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
            self.assertTrue(output["exhaustive_actual_path_crosscheck"]["all_type_B_Dyck_words_enumerated"])
            self.assertEqual(output["finite_audit_paths_per_completion"],19)

    def test_14_invalid_inputs_ast_json_types_and_no_solver_backdoor(self) -> None:
        invalid = [lambda: aov.vertical_H(1,2,0),lambda: aov.cohort_layers_z(0,-1),
                   lambda: aov.translation_coordinates("bad",4,2,3),
                   lambda: aov.recover_vertical_tables(0,aov.vertical_H,3,2),
                   lambda: aov.validate_completion({})]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        for path in (MODULE,VERIFIER,Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            imported = set()
            for node in ast.walk(tree):
                if isinstance(node,ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node,ast.ImportFrom) and node.module:
                    imported.add(node.module)
            self.assertFalse(any(name.startswith(("scipy","z3","ortools","pulp")) for name in imported))
        def check(value) -> None:
            if isinstance(value,dict):
                for item in value.values(): check(item)
            elif isinstance(value,list):
                for item in value: check(item)
            else:
                self.assertNotIsInstance(value,float)
        check(json.loads(WITNESS.read_text(encoding="utf-8")))
        check(json.loads(AUDIT.read_text(encoding="utf-8")))

    def test_15_documentation_registry_navigation_and_frozen_hashes(self) -> None:
        theorem = (ROOT/"文档"/"定理"/"面积四越区纵向曲率输运.md").read_text(encoding="utf-8")
        log = (ROOT/"思维过程"/"第131轮-2026-12-04.md").read_text(encoding="utf-8")
        readme = (ROOT/"README.md").read_text(encoding="utf-8")
        outcomes = (ROOT/"成果.md").read_text(encoding="utf-8")
        reproduction = (ROOT/"文档"/"复现.md").read_text(encoding="utf-8")
        registry = (ROOT/"主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("定理137.1","定理137.2","有限完成137.3","原问题仍未解决",HASH,AUDIT_HASH):
            self.assertIn(phrase,theorem)
        self.assertIn("第145轮",log)
        self.assertIn("当前正式成果到第141轮",readme)
        self.assertIn("第 57—147 节分别记录第 51—141 轮",outcomes)
        self.assertIn("through_round: 141",registry)
        self.assertIn("id: T154",registry)
        self.assertIn("第131轮聚焦验收记录",reproduction)
        self.assertIn("只读面积四越区纵向曲率输运验证.py",
                      (ROOT/"测试"/"README.md").read_text(encoding="utf-8"))
        self.assertEqual(digest(WITNESS),HASH); self.assertEqual(digest(AUDIT),AUDIT_HASH)
        for name,expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT/"见证"/"行运动"/name),expected,name)


if __name__ == "__main__":
    unittest.main()
