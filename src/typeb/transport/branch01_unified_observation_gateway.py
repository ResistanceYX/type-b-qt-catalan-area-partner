"""Branch 01 round 080: unified observation semantics and read-only total acceptance."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WORK = ROOT.parent
WITNESS = ROOT / "见证/运输/branch01-unified-observation-gateway.json"
INPUT_SCHEMA = "typeb.branch01.unified-observation-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.unified-observation-result.v1"
AUDIT_SCHEMA = "typeb.branch01.unified-observation-gateway.audit.v1"
CLAIM_IDS = ["B01-T200", "B01-T201"]
PREVIOUS_WITNESS_SHA256 = "008144ee736242d7e686c310ee43707715651324f8891cb76cf0e54676d8b61a"

ADAPTER_SPECS = [
    {
        "round": 71, "key": "finite_exact",
        "input_schema": "typeb.branch01.finite-transversal-model.v1",
        "output_schema": "typeb.branch01.finite-exact-visibility.result.v1",
        "claims": ["B01-T182", "B01-T183"], "analyzer": "analyze_finite_model",
        "module": "branch01_finite_exact_visibility",
        "module_path": "src/typeb/transport/branch01_finite_exact_visibility.py",
        "module_sha256": "16e0b6682ff0f40d7cd89e8e59b3a9963c2b6286f46395d30863e195ecf6d62a",
        "independent_path": "测试/只读分支01第071轮有限精确可见性验证.py",
        "independent_sha256": "aef7add188e5aa2d6062ac28906dac0dcc836658f34820aa34606411db78597c",
        "witness": "见证/运输/branch01-finite-exact-visibility.json",
        "witness_bytes": 19420,
        "witness_sha256": "a0253e777b6975c16263e6b3e19bfa4816035a40f73d489934da5c31ac10cb62",
        "seal_sha256": "760e3c2d807b3d0ec985fc16638f9a65634e56adb16df2004dd6c8492c1c2413",
        "information_class": "complete_finite_model", "certified_upper_bound": False,
    },
    {
        "round": 72, "key": "finite_inverse",
        "input_schema": "typeb.branch01.finite-affine-generator-family.v1",
        "output_schema": "typeb.branch01.finite-inverse-realization.result.v1",
        "claims": ["B01-T184", "B01-T185"], "analyzer": "analyze_inverse_family",
        "module": "branch01_finite_inverse_realization",
        "module_path": "src/typeb/transport/branch01_finite_inverse_realization.py",
        "module_sha256": "cf86534d1db0e904e71ba6fbee3c2b60fc48b7abb8d1344f36d43209a3bd8073",
        "independent_path": "测试/只读分支01第072轮有限逆实现验证.py",
        "independent_sha256": "2e7cde67e6d079ba9ea5288d07f285f9f51eb22868b775165c83e9f2fc74f539",
        "witness": "见证/运输/branch01-finite-inverse-realization.json",
        "witness_bytes": 21503,
        "witness_sha256": "6560d02e3adde5ff48d618a3b130d07477aef02664b06bdc095fca21bb23f254",
        "seal_sha256": "ed51f7857d5aa0277310a4bd2a63722727d5fd9f4af33758696b57bc4076d7d0",
        "information_class": "complete_inverse_target", "certified_upper_bound": False,
    },
    {
        "round": 73, "key": "clopen_inverse",
        "input_schema": "typeb.branch01.finite-clopen-threshold-target.v1",
        "output_schema": "typeb.branch01.clopen-threshold-inverse.result.v1",
        "claims": ["B01-T186", "B01-T187"], "analyzer": "analyze_target",
        "module": "branch01_clopen_threshold_inverse",
        "module_path": "src/typeb/transport/branch01_clopen_threshold_inverse.py",
        "module_sha256": "b764ba92b88aaa65172229a2b823c973f2e46942adff716b88262ac3dd07b74c",
        "independent_path": "测试/只读分支01第073轮紧零维阈值逆实现验证.py",
        "independent_sha256": "335f8f22dfb52922f85e4c22bc851ee329ff633acaa149f29fcda9f5eb82cd01",
        "witness": "见证/运输/branch01-clopen-threshold-inverse.json",
        "witness_bytes": 23375,
        "witness_sha256": "074b302792ff70c02329d3ecbdc1d89979ade58f3c17c23ebb7503eeb5da3c73",
        "seal_sha256": "0ad5d8f1249484fe6b9774493e088b5fba93aff1ec66309fb948ef64cc1fdd8b",
        "information_class": "complete_inverse_target", "certified_upper_bound": False,
    },
    {
        "round": 74, "key": "hierarchy_germ",
        "input_schema": "typeb.branch01.finite-hierarchy-germ-target.v1",
        "output_schema": "typeb.branch01.hierarchy-germ-inverse.result.v1",
        "claims": ["B01-T188", "B01-T189"], "analyzer": "analyze_target",
        "module": "branch01_hierarchy_germ_inverse",
        "module_path": "src/typeb/transport/branch01_hierarchy_germ_inverse.py",
        "module_sha256": "86b6319c9791bb16c52939b3325ff21fe5584bd60a55878cd3dbc7d84884eef4",
        "independent_path": "测试/只读分支01第074轮层级左胚逆实现验证.py",
        "independent_sha256": "15081637ed0bde0234a2058ac7156c47cf7d5a8b6ffa430da06967aad2de703d",
        "witness": "见证/运输/branch01-hierarchy-germ-inverse.json",
        "witness_bytes": 18151,
        "witness_sha256": "42ea0c37092a2e63210c42961db0e74b171883eb2d155a3f9e874ce228c5a5ea",
        "seal_sha256": "48639290dc3551d9c373a60c042cfa338e0b424a58b10640a5ac43569520c3a5",
        "information_class": "complete_inverse_target", "certified_upper_bound": False,
    },
    {
        "round": 75, "key": "finite_coordinate",
        "input_schema": "typeb.branch01.finite-cylinder-generator-family.v1",
        "output_schema": "typeb.branch01.finite-coordinate-sequence.result.v1",
        "claims": ["B01-T190", "B01-T191"], "analyzer": "analyze_target",
        "module": "branch01_finite_coordinate_sequence",
        "module_path": "src/typeb/transport/branch01_finite_coordinate_sequence.py",
        "module_sha256": "9bde54f324c01b2a01c651fd6aac1f28adb3b4a2541013aa2b3b69d0a9371065",
        "independent_path": "测试/只读分支01第075轮有限坐标序列可见性验证.py",
        "independent_sha256": "536cf8d572d9771949c89c53ee48a188f4d27567ac57990e762366687a62ea90",
        "witness": "见证/运输/branch01-finite-coordinate-sequence.json",
        "witness_bytes": 36961,
        "witness_sha256": "07fe3c69a49e999652281d4546a7a31eba29f8666b3c17c754b20c29dc6d9285",
        "seal_sha256": "ad25da1efdb41a1b028371dad6d63732b7a28551d33e96f91b923e6a38e17f61",
        "information_class": "complete_finite_generator_target", "certified_upper_bound": False,
    },
    {
        "round": 76, "key": "summable_tail",
        "input_schema": "typeb.branch01.summable-tail-view.v1",
        "output_schema": "typeb.branch01.summable-tail-view.result.v1",
        "claims": ["B01-T192", "B01-T193"], "analyzer": "analyze_target",
        "module": "branch01_summable_tail_modulus",
        "module_path": "src/typeb/transport/branch01_summable_tail_modulus.py",
        "module_sha256": "3135ba148ae2ab3a2e37b8265fc839f519cc1d6255f77bbae672051773c5f5a0",
        "independent_path": "测试/只读分支01第076轮可和尾界模验证.py",
        "independent_sha256": "ce6c9afd434f1ba70888138c257f60f2f0025d121b1232ea0e290b75acce30d0",
        "witness": "见证/运输/branch01-summable-tail-modulus.json",
        "witness_bytes": 16830,
        "witness_sha256": "cab62258c6e6cc2cf4b492ab8355a2847c836c889f22c326ca6a7922920340f5",
        "seal_sha256": "6c22a15fef9fd57b74e3150abfb49e76fc6cc73643872dcf10b1c18dfe57e260",
        "information_class": "certified_interval_prefix", "certified_upper_bound": True,
    },
    {
        "round": 77, "key": "nonsummable",
        "input_schema": "typeb.branch01.nonsummable-prefix-view.v1",
        "output_schema": "typeb.branch01.nonsummable-prefix-view.result.v1",
        "claims": ["B01-T194", "B01-T195"], "analyzer": "analyze_target",
        "module": "branch01_nonsummable_validity",
        "module_path": "src/typeb/transport/branch01_nonsummable_validity.py",
        "module_sha256": "1956ccf7cc9bf1e02b10b3964358e2d4534ef5d34747e332a95825c484d25c99",
        "independent_path": "测试/只读分支01第077轮非可和有效边界验证.py",
        "independent_sha256": "f5d940b1868b034025ab643a182de77c2994114f46d4865d383d0dcbd45436b6",
        "witness": "见证/运输/branch01-nonsummable-validity.json",
        "witness_bytes": 26127,
        "witness_sha256": "46ae9068cabd8e5aa55f331ead374f21d27a001cff8f75125c9987c5f8d931a3",
        "seal_sha256": "06db1f3aa0513b7a3a5417605d981d39bca34efef8fe9414a228726185f0a705",
        "information_class": "lower_bound_only_prefix", "certified_upper_bound": False,
    },
    {
        "round": 78, "key": "composition",
        "input_schema": "typeb.branch01.composition-prefix-view.v1",
        "output_schema": "typeb.branch01.composition-prefix-view.result.v1",
        "claims": ["B01-T196", "B01-T197"], "analyzer": "analyze_target",
        "module": "branch01_composition_visibility",
        "module_path": "src/typeb/transport/branch01_composition_visibility.py",
        "module_sha256": "ed6d7d500e1c2e8bdf8f35a1de294fd3fecd18606441ca2ef6294c01ece13c90",
        "independent_path": "测试/只读分支01第078轮模型复合可见性验证.py",
        "independent_sha256": "641c61784a9369697fb1abe0dd8d49079edbb6aea63ba7d2d5938e325716de45",
        "witness": "见证/运输/branch01-composition-visibility.json",
        "witness_bytes": 102644,
        "witness_sha256": "65387189390cd08e6346a4fd262a593f8dd9bd58920eb18e5febf6d83cc98aae",
        "seal_sha256": "2333e4c251b46497c660851e09a180eec24be58549288b637c5d1b4f01aa6e90",
        "information_class": "lower_bound_only_composition_prefix", "certified_upper_bound": False,
    },
    {
        "round": 79, "key": "path_cover",
        "input_schema": "typeb.branch01.path-cover-prefix-view.v1",
        "output_schema": "typeb.branch01.path-cover-prefix-view.result.v1",
        "claims": ["B01-T198", "B01-T199"], "analyzer": "analyze_target",
        "module": "branch01_path_cover_visibility",
        "module_path": "src/typeb/transport/branch01_path_cover_visibility.py",
        "module_sha256": "ccb1d5f4668b898d1ed3bc4fa6d3d6600d4fe836f210c6beefff3f51674ce8fa",
        "independent_path": "测试/只读分支01第079轮路径覆盖可见性验证.py",
        "independent_sha256": "8d97824ee3abff02ef99cdec7b715a6b281bcd48949fcef94550f98e672f03ca",
        "witness": "见证/运输/branch01-path-cover-visibility.json",
        "witness_bytes": 31376,
        "witness_sha256": PREVIOUS_WITNESS_SHA256,
        "seal_sha256": "ee1fecd6ef16af5b1670ea6c165937013833f21f11287c30f98dc9210410605f",
        "information_class": "lower_bound_only_path_prefix", "certified_upper_bound": False,
    },
]
BY_SCHEMA = {row["input_schema"]: row for row in ADAPTER_SPECS}
_MODULES = {}


def require(condition, message="round-080 requirement failed"):
    if not condition:
        raise ValueError(message)


def canonical_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def canonical_sha256(value) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_float(text):
    raise ValueError("JSON floating-point numbers are not accepted: " + text)


def reject_constant(text):
    raise ValueError("non-finite JSON constants are not accepted: " + text)


def parse_json(raw: bytes):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                          parse_float=reject_float, parse_constant=reject_constant)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid JSON input") from exc


def module_for(spec):
    number = spec["round"]
    if number not in _MODULES:
        _MODULES[number] = importlib.import_module("typeb.transport." + spec["module"])
    return _MODULES[number]


def normalize_request(request):
    require(type(request) is dict, "request must be an object")
    require(set(request) == {"schema", "target_schema", "payload"},
            "unknown or missing request fields")
    require(request["schema"] == INPUT_SCHEMA, "unified input schema")
    target = request["target_schema"]
    require(type(target) is str and target in BY_SCHEMA, "unknown target schema")
    payload = request["payload"]
    require(type(payload) is dict, "payload must be an object")
    require(payload.get("schema") == target, "target schema and payload schema differ")
    return {"schema": INPUT_SCHEMA, "target_schema": target, "payload": payload}


def decision_view(native):
    visibility = native.get("visibility")
    if type(visibility) is dict and {"absolute_level", "exact_sequence"} <= set(visibility):
        return {"applicable": True, "absolute_level": visibility["absolute_level"],
                "exact_sequence": visibility["exact_sequence"], "source": "native_visibility"}
    return {"applicable": False, "absolute_level": "not_applicable",
            "exact_sequence": "not_applicable", "source": "native_result_is_not_a_level_query"}


def analyze_request(request):
    normalized = normalize_request(request)
    spec = BY_SCHEMA[normalized["target_schema"]]
    module = module_for(spec)
    native = getattr(module, spec["analyzer"])(normalized["payload"])
    require(type(native) is dict and native.get("schema") == spec["output_schema"],
            "native output schema mismatch")
    return {
        "schema": OUTPUT_SCHEMA, "round": 80, "status": "PASS",
        "adapter": {
            "source_round": spec["round"], "key": spec["key"],
            "claim_ids": spec["claims"], "information_class": spec["information_class"],
            "certified_upper_bound_available": spec["certified_upper_bound"],
            "native_input_schema": spec["input_schema"],
            "native_output_schema": spec["output_schema"],
        },
        "decision": decision_view(native),
        "native_result_bytes": len(canonical_bytes(native)),
        "native_result_sha256": canonical_sha256(native),
        "native_result": native,
        "construction_reads_saved_target": False, "solver_used": False,
    }


def analyze_input_bytes(raw: bytes):
    return analyze_request(parse_json(raw))


def public_catalog():
    return [{"round": row["round"], "key": row["key"],
             "input_schema": row["input_schema"], "output_schema": row["output_schema"],
             "claim_ids": row["claims"], "information_class": row["information_class"],
             "certified_upper_bound_available": row["certified_upper_bound"]}
            for row in ADAPTER_SPECS]


def samples():
    return {
        71: {"schema": BY_SCHEMA["typeb.branch01.finite-transversal-model.v1"]["input_schema"],
             "vertices": ["a", "b"], "edges": [["a", "b"]],
             "weights": {"a": ["0", "2"], "b": ["3", "1"]}},
        72: {"schema": "typeb.branch01.finite-affine-generator-family.v1",
             "generators": [{"name": "only", "weight": "3/5", "direction": "7/11"}]},
        73: {"schema": "typeb.branch01.finite-clopen-threshold-target.v1",
             "coordinate_count": 2, "certificates": [
                 {"name": "whole", "fixed": {}, "weight": "1/3"},
                 {"name": "left", "fixed": {"0": 0}, "weight": "1/2"},
                 {"name": "second_bit", "fixed": {"1": 1}, "weight": "2"}]},
        74: {"schema": "typeb.branch01.finite-hierarchy-germ-target.v1",
             "coordinate_count": 2, "values": ["0", "1/2", "infinity", "2"]},
        75: {"schema": "typeb.branch01.finite-cylinder-generator-family.v1", "generators": [
             {"name": "right_half", "fixed": {"0": 1}, "weight": "1"},
             {"name": "zero_marker", "fixed": {"1": 1}, "weight": "0"}]},
        76: {"schema": "typeb.branch01.summable-tail-view.v1",
             "prefix_weights": ["1", "1/2", "1/4"], "active_prefix": [1, 0, 1],
             "tail_bound": "1/4", "level": "3/2", "time_exponent": 2},
        77: {"schema": "typeb.branch01.nonsummable-prefix-view.v1",
             "prefix_weights": ["1", "1", "1"], "active_prefix": [1, 0, 1],
             "level": "3/2"},
        78: {"schema": "typeb.branch01.composition-prefix-view.v1", "level": "3/2",
             "components": [
                 {"prefix_weights": ["1/2", "2"], "active_prefix": [1, 0]},
                 {"prefix_weights": ["1", "1/4"], "active_prefix": [1, 1]}]},
        79: {"schema": "typeb.branch01.path-cover-prefix-view.v1",
             "shared_prefix": ["1", "1/2", "1/4"],
             "increment_prefix": ["0", "1", "1/2"],
             "a_prefix": [1, 1, 0], "b_prefix": [0, 1, 1], "level": "3/2"},
    }


def external_route_audit():
    rows = []
    for spec in ADAPTER_SPECS:
        payload = samples()[spec["round"]]
        request = {"schema": INPUT_SCHEMA, "target_schema": spec["input_schema"],
                   "payload": payload}
        result = analyze_request(request)
        native = result["native_result"]
        number = spec["round"]
        if number == 71:
            require(native["late"]["strictly_after"] == "3")
            require(native["eta"] == "1" and native["gamma"] == "3")
        elif number == 72:
            require(native["statistics"]["generator_count"] == 1)
            require(native["statistics"]["transversal_count"] == 1)
        elif number == 73:
            require([row["threshold"] for row in native["points"]] ==
                    ["5/6", "17/6", "1/3", "7/3"])
        elif number == 74:
            require(native["strict_left_jump_spectrum"] == ["0", "1/2", "2"])
        elif number == 75:
            require(native["statistics"]["feasible_atom_count"] == 4)
            require(native["statistics"]["exact_visible_atom_count"] == 2)
        elif number == 76:
            require(result["decision"]["absolute_level"] == "member")
            require(result["decision"]["exact_sequence"] == "no")
        else:
            require(result["decision"]["absolute_level"] == "nonmember")
            require(result["decision"]["exact_sequence"] == "no")
        rows.append({"source_round": number, "request": request, "result": result})
    return {"route_count": len(rows), "native_schema_match_count": len(rows),
            "rows": rows, "violation_count": 0}


def interval_answers(values, level):
    lower, upper = min(values), max(values)
    level_answer = ("member" if upper <= level else
                    "nonmember" if lower > level else "undetermined")
    exact_answer = "no" if lower > 0 else "yes" if upper == 0 else "undetermined"
    expected_level = ("member" if all(value <= level for value in values) else
                      "nonmember" if all(value > level for value in values) else "undetermined")
    expected_exact = ("yes" if all(value == 0 for value in values) else
                      "no" if all(value != 0 for value in values) else "undetermined")
    require(level_answer == expected_level and exact_answer == expected_exact)
    return level_answer, exact_answer


def finite_extension_census():
    universe = (Fraction(0), Fraction(1, 2), Fraction(2))
    levels = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))
    subsets = []
    for mask in range(1, 8):
        subsets.append(tuple(universe[index] for index in range(3) if mask & (1 << index)))
    rows = []
    level_queries = definite_answers = 0
    exact_by_subset = {}
    level_by_subset = {}
    for values in subsets:
        answers = {}
        for level in levels:
            level_answer, exact_answer = interval_answers(values, level)
            answers[str(level)] = level_answer
            level_queries += 1
            definite_answers += level_answer != "undetermined"
            if level == levels[0]:
                exact_by_subset[values] = exact_answer
        definite_answers += exact_by_subset[values] != "undetermined"
        level_by_subset[values] = answers
        rows.append({"compatible_thresholds": [str(value) for value in values],
                     "threshold_lower": str(min(values)), "threshold_upper": str(max(values)),
                     "level_answers": answers, "exact_zero_answer": exact_by_subset[values]})
    refinement_checks = 0
    for fine in subsets:
        for coarse in subsets:
            if not set(fine) <= set(coarse):
                continue
            require(set(fine) <= set(coarse))
            for level in levels:
                old = level_by_subset[coarse][str(level)]
                new = interval_answers(fine, level)[0]
                require(old == "undetermined" or old == new)
                refinement_checks += 1
            old_exact = exact_by_subset[coarse]
            new_exact = interval_answers(fine, levels[0])[1]
            require(old_exact == "undetermined" or old_exact == new_exact)
            refinement_checks += 1
    require(level_queries == 28 and len(rows) == 7 and refinement_checks == 95)
    return {"name": "separately_named_finite_compatible_extension_census",
            "threshold_universe": [str(value) for value in universe],
            "observation_count": 7, "level_query_count": level_queries,
            "exact_zero_query_count": 7, "definite_answer_count": definite_answers,
            "refinement_pair_count": 19, "refinement_preservation_check_count": refinement_checks,
            "rows": rows, "finite_audit_replaces_general_proof": False,
            "violation_count": 0}


def invalid_input_audit():
    valid = {"schema": INPUT_SCHEMA,
             "target_schema": ADAPTER_SPECS[-1]["input_schema"],
             "payload": samples()[79]}
    unknown_field = dict(valid)
    unknown_field["extra"] = 0
    mismatch = dict(valid)
    mismatch["target_schema"] = ADAPTER_SPECS[0]["input_schema"]
    unknown = {"schema": INPUT_SCHEMA, "target_schema": "typeb.unknown.v1",
               "payload": {"schema": "typeb.unknown.v1"}}
    negative = {"schema": INPUT_SCHEMA, "target_schema": ADAPTER_SPECS[-1]["input_schema"],
                "payload": dict(samples()[79], increment_prefix=["-1", "1", "1/2"])}
    cases = [
        ("duplicate_outer_key", canonical_bytes(valid).decode().replace(
            '"schema":"' + INPUT_SCHEMA + '",',
            '"schema":"' + INPUT_SCHEMA + '","schema":"' + INPUT_SCHEMA + '",', 1).encode()),
        ("unknown_outer_field", canonical_bytes(unknown_field)),
        ("target_payload_mismatch", canonical_bytes(mismatch)),
        ("unknown_target_schema", canonical_bytes(unknown)),
        ("nested_float", canonical_bytes(valid).decode().replace('"1/2"', '0.5', 1).encode()),
        ("duplicate_inner_key", canonical_bytes(valid).decode().replace(
            '"level":"3/2"', '"level":"3/2","level":"3/2"', 1).encode()),
        ("native_negative_weight", canonical_bytes(negative)),
        ("invalid_utf8", b"\xff"),
    ]
    rows = []
    for name, raw in cases:
        try:
            analyze_input_bytes(raw)
        except (ValueError, AssertionError):
            rows.append({"name": name, "rejected": True})
        else:
            raise AssertionError("invalid unified input accepted: " + name)
    return {"invalid_input_count": len(rows), "rows": rows, "violation_count": 0}


def previous_total_acceptance():
    rows = []
    for spec in ADAPTER_SPECS:
        number = spec["round"]
        module = module_for(spec)
        for field in ("module_path", "independent_path"):
            require(sha256((ROOT / spec[field]).read_bytes()) ==
                    spec[field.replace("_path", "_sha256")], (number, field))
        seal_path = WORK / f"round{number:03d}-seal-summary.json"
        seal_raw = seal_path.read_bytes()
        require(sha256(seal_raw) == spec["seal_sha256"])
        seal = json.loads(seal_raw.decode("utf-8"))
        require(seal["status"] == "FINAL_READONLY_SEAL_OK" and seal["round"] == number)
        result = module.build_audit()
        fresh = module.witness_payload(result) if number in (71, 72) else result
        fresh_raw = canonical_bytes(fresh)
        saved_raw = (ROOT / spec["witness"]).read_bytes()
        require(fresh_raw == saved_raw, ("previous witness mismatch", number))
        require(len(saved_raw) == spec["witness_bytes"])
        require(sha256(saved_raw) == spec["witness_sha256"])
        rows.append({"round": number, "claim_ids": spec["claims"],
                     "witness_path": spec["witness"], "witness_bytes": len(saved_raw),
                     "witness_sha256": sha256(saved_raw),
                     "fresh_recompute_byte_identical": True,
                     "native_module_integrity_verified": True,
                     "native_independent_integrity_verified": True,
                     "seal_summary_path": str(seal_path),
                     "seal_summary_bytes": len(seal_raw),
                     "seal_summary_sha256": sha256(seal_raw),
                     "seal_status": seal["status"]})
    require(sum(len(row["claim_ids"]) for row in rows) == 18)
    return {"name": "round071_through_round079_read_only_total_acceptance",
            "round_count": 9, "claim_count": 18, "witness_count": 9,
            "native_main_module_count": 9, "native_independent_module_count": 9,
            "fresh_witness_recompute_count": 9, "rows": rows, "violation_count": 0}


def general_unified_law():
    return {
        "B01-T200": {
            "observation": "a nonempty set E(o) of compatible targets",
            "refinement": "o' refines o iff E(o') is a subset of E(o)",
            "strongest_sound_answer": "yes if all extensions satisfy P; no if none satisfy P; undetermined otherwise",
            "refinement_preservation": "a definite answer at a coarser observation remains unchanged at every refinement",
            "level_rule": "lower>L implies nonmember; certified upper<=L implies member",
            "exact_zero_rule": "lower>0 implies no; certified upper=0 implies yes",
            "sharpness_condition": "the interval rules are strongest exactly when lower and upper range over all compatible thresholds",
            "assumed_bound_caveat": "an externally assumed tail bound gives soundness, not automatic sharpness",
        },
        "B01-T201": {
            "unified_input_schema": INPUT_SCHEMA, "unified_output_schema": OUTPUT_SCHEMA,
            "native_schema_count": 9, "source_rounds": [71, 72, 73, 74, 75, 76, 77, 78, 79],
            "native_result_preserved": True, "native_claim_ownership_preserved": True,
            "duplicate_keys_and_floats_rejected_at_every_depth": True,
            "not_applicable_is_not_a_negative_answer": True,
            "previous_witnesses_freshly_recomputed": True,
            "round071_round072_witness_wrapper_required": True,
            "arbitrary_model_classification_claimed": False,
            "finite_prefix_promoted_to_infinite_certificate": False,
        },
    }


def build_audit():
    routes = external_route_audit()
    finite = finite_extension_census()
    invalid = invalid_input_audit()
    total = previous_total_acceptance()
    result = {
        "schema": AUDIT_SCHEMA, "round": 80, "direct_previous_round": 79,
        "claims": CLAIM_IDS, "status": "PASS",
        "general_unified_law": general_unified_law(),
        "adapter_catalog": public_catalog(),
        "external_route_census": routes,
        "invalid_input_audit": invalid,
        "finite_compatible_extension_census": finite,
        "previous_total_acceptance": total,
        "construction": {
            "reads_saved_round080_target": False, "solver_used": False,
            "ordinary_external_analysis_reads_repository_files": False,
            "total_acceptance_reads_only_previous_seals_and_witnesses": True,
            "finite_target_audit_separately_named": True,
        },
        "boundaries": {
            "round066_formal_objects_created": False,
            "all_arbitrary_infinite_models_classified": False,
            "undetermined_means_no": False,
            "assumed_tail_bounds_inferred_from_prefixes": False,
            "previous_witnesses_modified": False,
            "remote_upload_performed": False, "package_created": False,
            "next_round_authorized": False,
        },
        "previous_round_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "violation_count": (routes["violation_count"] + invalid["violation_count"] +
                            finite["violation_count"] + total["violation_count"]),
    }
    require(result["violation_count"] == 0)
    return result


def audit_payload(audit):
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 80, "claims": CLAIM_IDS,
        "status": audit["status"], "native_route_count": audit["external_route_census"]["route_count"],
        "invalid_input_count": audit["invalid_input_audit"]["invalid_input_count"],
        "extension_observation_count": audit["finite_compatible_extension_census"]["observation_count"],
        "refinement_preservation_check_count": audit["finite_compatible_extension_census"]["refinement_preservation_check_count"],
        "previous_round_count": audit["previous_total_acceptance"]["round_count"],
        "previous_witness_recompute_count": audit["previous_total_acceptance"]["fresh_witness_recompute_count"],
        "violation_count": audit["violation_count"],
        "construction_reads_saved_target": False, "solver_used": False,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": str(WITNESS.relative_to(ROOT)),
        "witness_bytes": len(raw), "witness_sha256": sha256(raw),
    }


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    require(audit["status"] == "PASS" and audit["violation_count"] == 0)
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))


def read_witness(path=None):
    path = WITNESS if path is None else Path(path)
    raw = path.read_bytes()
    saved = parse_json(raw)
    require(type(saved) is dict and saved.get("schema") == AUDIT_SCHEMA)
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 80)
    require(saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    fresh = build_audit()
    require(canonical_bytes(saved) == canonical_bytes(fresh), "frozen witness mismatch")
    return audit_payload(fresh)


def replay_saved(saved):
    require(canonical_bytes(saved) == canonical_bytes(build_audit()))
    return audit_payload(saved)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--analyze", type=Path)
    parser.add_argument("--catalog", action="store_true")
    args = parser.parse_args(argv)
    require(sum(bool(value) for value in (args.write_witness, args.verify,
                args.replay_read_only, args.analyze is not None, args.catalog)) <= 1,
            "choose at most one operation")
    if args.write_witness:
        write_witness()
        print(canonical_bytes({"status": "WROTE_ONCE", "witness": str(WITNESS.relative_to(ROOT)),
                               "witness_bytes": WITNESS.stat().st_size,
                               "witness_sha256": sha256(WITNESS.read_bytes())}).decode())
    elif args.verify:
        print(canonical_bytes(verify_witness(read_witness(args.witness))).decode())
    elif args.replay_read_only:
        print(canonical_bytes(replay_saved(read_witness(args.witness))).decode())
    elif args.analyze is not None:
        raw = sys.stdin.buffer.read() if str(args.analyze) == "-" else args.analyze.read_bytes()
        print(canonical_bytes(analyze_input_bytes(raw)).decode())
    elif args.catalog:
        print(canonical_bytes({"schema": INPUT_SCHEMA, "adapters": public_catalog()}).decode())
    else:
        print(canonical_bytes(audit_payload(build_audit())).decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
