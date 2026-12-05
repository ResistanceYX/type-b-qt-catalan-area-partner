#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import itertools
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
from typeb.rowmotion import area_four_overflow_joint_cohort_extension as ajce
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_vertical_curvature as aov
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合cohort延拓.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区联合cohort延拓有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区联合cohort延拓验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_joint_cohort_extension.py"
HASH = "f52cce47e2527ddad93384b19a5eeb8fc5f400b19faabb448e9ec308e83b005e"
AUDIT_HASH = "cc907162076ba5df4d327f489478205f947f55003ff1cacde7e75c55bda7e09e"
OLD_WITNESSES = {
    "面积四越区cohort曲率冻结.json": "79db930642ef4af47ee018296b8672af7d9c48a7071f50e51121a20e34bd4f54",
    "面积四越区cohort曲率冻结有限审计.json": "cfc82b297442780df5f7b8ee34c2c9af04322959fa0de1bcfb81cd6ee2575db3",
    "面积四越区纵向曲率输运.json": "2d7ae6b10440e60a256d6d4b70a439617c9b75c35e09f8cf0fdceca6d696d5a2",
    "面积四越区纵向曲率输运有限审计.json": "7222a6a87d1cf0a1af9f4f32dcd11a4fdba2d85116459ddedbf108096188db07",
    "面积四越区纤维均匀轨道输运.json": "fbfadda9f9ed37ef142d66c19f30b0e3208d0f8688b3571e51b17bdb3402b238",
    "面积四越区纤维均匀轨道输运有限审计.json": "945f2e5396f20a13ae36c7f5b54a059aa9f441cfb4e33c17cb49cf8c1b56545d",
    "面积四越区均匀轨道输运.json": "40fc3b763d9de7c93c52f7c2a2c4c0469fdb8f332072038362b8bc9c8e36b971",
    "面积四越区均匀轨道输运有限审计.json": "1d11d84d59e1f798d4dc8a85ce0b6e40d69bdbfbb071935e7ca8ec7d307f1900",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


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


class Round133Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = ajce.build_analysis()
        cls.audit = ajce.build_saved_target_audit()

    def test_01_frozen_hashes_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 4341)
        self.assertEqual(AUDIT.stat().st_size, 34989)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        main = json.loads(WITNESS.read_text(encoding="utf-8"))
        audit = json.loads(AUDIT.read_text(encoding="utf-8"))
        self.assertEqual(main["metadata"]["round"], 133)
        self.assertFalse(main["metadata"]["construction_reads_target_coefficients"])
        self.assertTrue(main["metadata"]["joint_affine_shear_and_tail_birth_proved"])
        self.assertEqual(audit["metadata"]["ordered_joint_completions_at_order9"], 940)
        self.assertTrue(audit["metadata"]["finite_completion_constructed_through_order_9"])
        self.assertFalse(audit["metadata"]["completion_beyond_order9_constructed"])
        self.assertFalse(audit["metadata"]["original_problem_solved"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT/"见证"/"行运动"/name), expected, name)

    def test_02_birth_capacity_recurrence_and_actual_paths(self) -> None:
        self.assertEqual([ajce.birth_order(a) for a in range(8)], [4,5,6,8,10,12,14,16])
        total = 0
        for n in range(4, 61):
            rows = aors.overflow_records(n)
            self.assertEqual(ajce.total_capacity(n), len(rows))
            self.assertEqual(ajce.active_cohort_count(n), len({r["age"] for r in rows}))
            for age in {r["age"] for r in rows}:
                self.assertEqual(ajce.cohort_length(n,age), max(0,n-ajce.birth_order(age)+1))
            if n < 60:
                rec = ajce.capacity_recurrence(n)
                self.assertEqual(rec["N_next"], rec["N_n"]+rec["C_n"]+rec["new_cohort_at_next_order"])
        for n in range(4,13):
            formula = aors.overflow_records(n)
            actual = aors.overflow_records(n,direct=True)
            self.assertEqual([(r["pair_i"],r["pair_j"],r["age"]) for r in formula],
                             [(r["pair_i"],r["pair_j"],r["age"]) for r in actual])
            for row in actual:
                self.assertEqual(research.area(row["path_word"]),4)
                partition = asf.cross_pair_target(n,row["pair_i"],row["pair_j"])
                self.assertEqual(gsp.root_filter_partition(n,row["path_word"]),partition)
                self.assertEqual(gsp.path_from_partition(n,partition),row["path_word"])
            total += len(actual)
        self.assertEqual(total,131)

    def test_03_affine_shear_is_necessary_and_sufficient(self) -> None:
        checked = 0
        for old in ([2], [3,5], [4,7,6], [2,5,11,8]):
            for beta in range(-2,3):
                for rho in ([None] if len(old)==1 else range(-2,3)):
                    for tail in range(-1,4):
                        ext = ajce.shear_birth_extension(old,beta,rho,tail)
                        layers = list(ext["layers"])
                        recovered = ajce.extension_from_layers(old,layers)
                        self.assertEqual(recovered,ext)
                        old_seconds = ajce.second_differences(old)
                        self.assertEqual(ajce.second_differences(layers)[:len(old_seconds)],old_seconds)
                        if len(old)>=2:
                            self.assertEqual(ext["new_curvature"],ajce.second_differences(layers)[-1])
                        checked += 1
        self.assertEqual(checked,400)
        with self.assertRaises(ValueError):
            ajce.extension_from_layers([1,2,3],[2,4,7,9])

    def test_04_table_updates_include_noncanonical_newborn_choice(self) -> None:
        transitions = 0
        for age in range(8):
            for z in range(1,14):
                old = ajce.demo_table(age,z-1)
                new = ajce.demo_table(age,z)
                layers = aov.cohort_layers_z(age,z)
                beta = 1+aov.demo_B(z-1,age)-aov.demo_B(z,age)
                rho = aov.demo_D(z,age)-aov.demo_D(z-1,age) if z>=2 else None
                updated = ajce.extend_tables(age,old,beta,rho,layers[-1],
                                             aov.demo_A(1,age) if z==1 else None)
                self.assertEqual(updated,new)
                self.assertEqual(ajce.layers_at(age,z,updated),layers)
                transitions += 1
        arbitrary = ajce.arbitrary_joint_example()
        self.assertTrue(arbitrary["all_old_table_entries_preserved"])
        self.assertEqual(arbitrary["extensions"]["0"]["new_curvature"],3)
        self.assertEqual(arbitrary["extensions"]["1"]["new_curvature"],11)
        self.assertIsNone(arbitrary["extensions"]["2"]["new_curvature"])
        self.assertEqual(transitions,104)

    def test_05_independent_ages_and_strict_prefixes(self) -> None:
        example = ajce.arbitrary_joint_example()
        before = {int(a):{k:tuple(v) for k,v in tab.items()}
                  for a,tab in example["before_A_B_D"].items()}
        after = {int(a):{k:tuple(v) for k,v in tab.items()}
                 for a,tab in example["after_A_B_D"].items()}
        params = {int(a):p for a,p in example["parameters"].items()}
        self.assertEqual(ajce.joint_extension(before,params),after)
        for age in before:
            single = ajce.joint_extension({age:before[age]},{age:params[age]})[age]
            self.assertEqual(single,after[age])
            for name in ("A","B","D"):
                self.assertEqual(after[age][name][:len(before[age][name])],before[age][name])

    def test_06_main_formula_counts_and_target_free_example(self) -> None:
        cert = self.main["formula_and_joint_certificate"]
        self.assertEqual(cert["formula_cohort_rows"],897)
        self.assertEqual(cert["joint_transitions_checked"],867)
        self.assertEqual(cert["formula_overflow_positions"],18271)
        self.assertEqual(cert["capacity_recurrences_checked"],56)
        self.assertEqual(cert["direct_overflow_paths"],131)
        self.assertEqual(cert["old_frozen_curvatures_checked"],15669)
        self.assertEqual(cert["new_tail_births_checked"],838)
        self.assertTrue(cert["finite_replay_is_not_the_arbitrary_order_proof"])
        self.assertFalse(cert["saved_target_read"])
        self.assertEqual(self.main["summary"]["order9_completion_count_in_main_witness"],0)

    def test_07_candidate_enumeration_is_complete_on_forced_support(self) -> None:
        residual = Counter({8:3,10:1,11:6,12:4,13:2,14:1})
        support = sorted(residual)
        old_layers = {0:[7,8,9,10,11],1:[9,9,10,11],2:[7,9,9],3:[10]}
        for age,old in old_layers.items():
            expected = {}
            pairs = [(p,None) for p in support] if len(old)==1 else itertools.product(support,support)
            for p,q in pairs:
                beta = p-old[0]
                rho = None if len(old)==1 else beta-(q-old[1])
                prefix = [old[x]+beta-x*(rho or 0) for x in range(len(old))]
                if any(v not in residual for v in prefix):
                    continue
                for tail in support:
                    layers = tuple(prefix+[tail])
                    counts = Counter(layers)
                    if all(counts[v]<=residual[v] for v in counts):
                        expected[layers] = (beta,rho,tail)
            actual = ajce.options_for_previous(old,residual)
            self.assertEqual({c["layers"] for c in actual},set(expected))
            for c in actual:
                self.assertEqual((c["beta"],c["rho"],c["tail"]),expected[c["layers"]])
        self.assertEqual({a:len(ajce.options_for_previous(v,residual)) for a,v in old_layers.items()},
                         {0:14,1:27,2:66,3:34})

    def test_08_full_cartesian_census_940_and_417(self) -> None:
        audit = self.audit
        self.assertEqual(audit["candidate_counts_by_age"],{"0":14,"1":27,"2":66,"3":34})
        self.assertEqual(audit["used_candidate_counts_by_age"],{"0":14,"1":21,"2":41,"3":28})
        self.assertEqual(audit["cartesian_product_size"],848232)
        self.assertEqual(audit["recursive_exact_completion_count"],940)
        self.assertEqual(audit["independent_full_cartesian_exact_completion_count"],940)
        triples = audit["distinct_new_birth_curvature_triples"]
        self.assertEqual(len(triples),417)
        self.assertEqual(len({tuple(v) for v in triples}),417)
        self.assertIn([-7,-6,-2],triples); self.assertIn([-7,-6,-1],triples)
        self.assertTrue(audit["finite_problem"]["not_a_count_of_the_whole_vertical_curvature_class"])

    def test_09_canonical_alternative_and_round132_prefix(self) -> None:
        canonical = self.audit["canonical_completion"]
        alternative = self.audit["alternative_completion"]
        self.assertEqual(canonical["new_birth_curvature_triple"],[-7,-6,-2])
        self.assertEqual(alternative["new_birth_curvature_triple"],[-7,-6,-1])
        self.assertEqual(canonical["order9_layers"],
                         {"0":[10,11,12,13,14,8],"1":[11,11,12,13,8],"2":[8,11,12,11],"3":[11,12]})
        self.assertEqual(alternative["order9_layers"]["2"],[8,11,12,12])
        self.assertEqual(alternative["order9_layers"]["3"],[11,11])
        self.assertEqual(canonical["explicit_A_B_D"]["2"]["A"][-1],6)
        self.assertEqual(alternative["explicit_A_B_D"]["2"]["A"][-1],5)
        self.assertEqual(canonical["explicit_A_B_D"]["3"]["D"][-1],0)
        self.assertEqual(alternative["explicit_A_B_D"]["3"]["D"][-1],1)
        old = afc.explicit_frozen_completion()
        for key in ("canonical_completion","alternative_completion"):
            comp = {int(a):{n:tuple(v) for n,v in tab.items()}
                    for a,tab in self.audit[key]["explicit_A_B_D"].items()}
            ajce.validate_audit_completion(comp)
            for age in old:
                for name in ("A","B","D"):
                    self.assertEqual(comp[age][name][:len(old[age][name])],old[age][name])

    def test_10_49_paths_and_both_selected_completions_match(self) -> None:
        audit = self.audit
        self.assertEqual(audit["path_counts_by_order"],
                         {"4":1,"5":3,"6":6,"7":9,"8":13,"9":17})
        rows = audit["low_order_assignments_for_canonical_completion"]
        self.assertEqual(len(rows),49); self.assertEqual(len({r["path_word"] for r in rows}),49)
        for row in rows:
            n,word = row["n"],row["path_word"]
            partition = asf.cross_pair_target(n,row["pair_i"],row["pair_j"])
            self.assertEqual(gsp.root_filter_partition(n,word),partition)
            self.assertEqual(gsp.path_from_partition(n,partition),word)
        for n in range(4,10):
            expected = Counter(dict(audit["residual_layers"][str(n)]))
            self.assertEqual(Counter(r["forced_layer"] for r in rows if r["n"]==n),expected)
        alternative9 = audit["order9_assignments_for_alternative_completion"]
        self.assertEqual(len(alternative9),17)
        self.assertEqual(Counter(r["forced_layer"] for r in alternative9),
                         Counter(dict(audit["residual_layers"]["9"])))

    def test_11_main_build_is_target_and_audit_isolated(self) -> None:
        with mock.patch.object(ajce,"build_saved_target_audit",side_effect=AssertionError("audit called")) as audit_call, \
             mock.patch.object(aojr,"saved_target_audit",side_effect=AssertionError("target called")) as target_call:
            result = ajce.build_analysis()
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertFalse(result["metadata"]["finite_saved_target_audit_in_main_witness"])
        audit_call.assert_not_called(); target_call.assert_not_called()

    def test_12_deterministic_field_and_byte_reconstruction(self) -> None:
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")),self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")),self.audit)
        self.assertEqual(WITNESS.read_bytes(),serialized(self.main))
        self.assertEqual(AUDIT.read_bytes(),serialized(self.audit))
        self.assertEqual(ajce.verify_witness()["joint_transitions_checked"],867)
        self.assertEqual(ajce.verify_audit_witness()["finite_completions_at_order9"],940)

    def test_13_tamper_hash_mismatch_and_no_overwrite(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); bad = root/"bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_overflow_positions"] += 1
            bad.write_text(json.dumps(raw,ensure_ascii=False),encoding="utf-8")
            with self.assertRaises(ajce.VerificationError): ajce.verify_witness(bad)
            with self.assertRaises(ajce.VerificationError): ajce.write_new({},bad)
            rejected = run_replay(bad,AUDIT,hashes=False)
            self.assertNotEqual(rejected.returncode,0)
            self.assertIn("replay failed",rejected.stderr)
            mismatch = run_replay(WITNESS,AUDIT,hashes=False)
            self.assertEqual(mismatch.returncode,0,mismatch.stderr)

    def test_14_optimized_refusal_dual_replay_and_exhaustion(self) -> None:
        env = os.environ.copy(); env["PYTHONPATH"] = str(ROOT/"src")
        refused = subprocess.run([sys.executable,"-O","-m",
                                  "typeb.rowmotion.area_four_overflow_joint_cohort_extension","--verify"],
                                 cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode,0)
        for optimized in (False,True):
            result = run_replay(optimized=optimized)
            self.assertEqual(result.returncode,0,result.stderr)
            output = json.loads(result.stdout)
            self.assertTrue(output["field_identical"] and output["byte_identical"])
            self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
            self.assertEqual(output["finite_completions_at_order9"],940)
            self.assertEqual(output["distinct_birth_curvature_triples"],417)
            self.assertEqual(output["finite_audit_paths_per_selected_completion"],49)
            self.assertEqual(output["exhaustive_actual_path_crosscheck"]["actual_overflow_paths_checked"],49)
            self.assertTrue(output["exhaustive_actual_path_crosscheck"]["all_type_B_Dyck_words_enumerated"])
            self.assertFalse(output["target_file_read"])

    def test_15_invalid_inputs_ast_json_types_no_solver_and_documentation(self) -> None:
        invalid = [lambda: ajce.birth_order(-1), lambda: ajce.total_capacity(3),
                   lambda: ajce.shear_birth_extension([1],0,0,2),
                   lambda: ajce.extension_from_layers([1],[1]),
                   lambda: ajce.extend_tables(0,ajce.demo_table(0,0),0,None,2,-0.5),
                   lambda: ajce.options_for_previous([],Counter({1:1})),
                   lambda: ajce.validate_audit_completion({})]
        for call in invalid:
            with self.assertRaises(ValueError): call()
        for path in (MODULE,VERIFIER,Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8")); imported = set()
            for node in ast.walk(tree):
                if isinstance(node,ast.Import): imported.update(alias.name for alias in node.names)
                elif isinstance(node,ast.ImportFrom) and node.module: imported.add(node.module)
            self.assertFalse(any(name.startswith(("scipy","z3","ortools","pulp")) for name in imported))
        verifier_text = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb",verifier_text); self.assertNotIn("import typeb",verifier_text)
        def check(value) -> None:
            if isinstance(value,dict):
                for item in value.values(): check(item)
            elif isinstance(value,list):
                for item in value: check(item)
            else: self.assertNotIsInstance(value,float)
        check(json.loads(WITNESS.read_text(encoding="utf-8")))
        check(json.loads(AUDIT.read_text(encoding="utf-8")))
        theorem = (ROOT/"文档"/"定理"/"面积四越区联合cohort延拓.md").read_text(encoding="utf-8")
        log = (ROOT/"思维过程"/"第133轮-2026-12-04.md").read_text(encoding="utf-8")
        readme = (ROOT/"README.md").read_text(encoding="utf-8")
        outcomes = (ROOT/"成果.md").read_text(encoding="utf-8")
        reproduction = (ROOT/"文档"/"复现.md").read_text(encoding="utf-8")
        registry = (ROOT/"主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("定理139.1","定理139.2","有限完成139.3","非识别139.4","原问题仍未解决",HASH,AUDIT_HASH):
            self.assertIn(phrase,theorem)
        self.assertIn("第145轮",log)
        self.assertIn("当前正式成果到第160轮",readme)
        self.assertIn("第 57—166 节分别记录第 51—160 轮",outcomes)
        self.assertIn("through_round: 160",registry)
        self.assertIn("id: T159",registry)
        self.assertIn("第133轮聚焦验收记录",reproduction)
        self.assertIn("只读面积四越区联合cohort延拓验证.py",(ROOT/"测试"/"README.md").read_text(encoding="utf-8"))
        self.assertEqual(digest(WITNESS),HASH); self.assertEqual(digest(AUDIT),AUDIT_HASH)
        for name,expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT/"见证"/"行运动"/name),expected,name)


if __name__ == "__main__":
    unittest.main()
