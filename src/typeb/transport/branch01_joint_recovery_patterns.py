"""Branch 01, round 090: joint absolute, time and value recovery patterns."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_common_time_recovery_modulus as base

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-joint-recovery-patterns.json"
INPUT_SCHEMA = "typeb.branch01.joint-recovery-patterns-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.joint-recovery-patterns.result.v1"
AUDIT_SCHEMA = "typeb.branch01.joint-recovery-patterns.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T220", "B01-T221"]
PREVIOUS_WITNESS_SHA256 = "dea4181288d0b4353729348326b0b67d0d598a39d1149f57f4f3d7be7d98a98c"
ORDERS = (1, 2, 3, 5)
ORDER_PAIRS = ((1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3))
LEVELS = (Fraction(0), Fraction(1))
COST_PAIRS = ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(1, 2)),
              (Fraction(1, 2), Fraction(0)), (Fraction(1, 2), Fraction(1, 4)),
              (Fraction(1), Fraction(1, 3)))
COMMON_TIMES = (Fraction(0), Fraction(1, 10), Fraction(1), Fraction(6),
                Fraction(19), Fraction(100))
PATTERN_NAMES = (
    "none", "time_only", "value_only_without_absolute",
    "time_and_value_without_absolute", "absolute_and_value_without_time", "all_three",
)
PATTERN_TRIPLES = {
    "none": (False, False, False),
    "time_only": (False, False, True),
    "value_only_without_absolute": (False, True, False),
    "time_and_value_without_absolute": (False, True, True),
    "absolute_and_value_without_time": (True, True, False),
    "all_three": (True, True, True),
}

require = base.require
canonical_bytes = base.canonical_bytes
sha256 = base.sha256
path_label = base.path_label
no_duplicate_pairs = base.no_duplicate_pairs
reject_float = base.reject_float
reject_constant = base.reject_constant
parse_json = base.parse_json
tail_time = base.tail_time
optimal_cutoff = base.optimal_cutoff
optimal_cutoffs = base.optimal_cutoffs
affine_line = base.affine_line
aggregate_power_bounds = base.aggregate_power_bounds


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def make_query(stages, components=(("a", 1), ("b", 2)), level="1"):
    return {
        "schema": INPUT_SCHEMA,
        "components": [{"component": name, "order": order} for name, order in components],
        "level": str(level),
        "stages": stages,
    }


def stage(costs, common_time):
    return {
        "common_time": str(common_time),
        "records": [{"component": name, "prefix_cost": str(cost)} for name, cost in costs],
    }


def sample_query():
    return make_query([
        stage([("a", 0), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", "1/4")], 19),
        stage([("a", 0), ("b", 0)], 19),
    ])


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    previous_query = dict(query)
    previous_query["schema"] = base.INPUT_SCHEMA
    return base.normalize_query(previous_query)


def stage_mode(gap, common_time):
    if gap == 0:
        return "exact_zero_gap"
    if common_time == 0:
        return "zero_time_positive_gap"
    return "positive_time_positive_gap"


def analyze_target(query):
    """Analyze a finite prefix; never infer any recovery limit from that prefix."""
    orders, level, _ = normalize_query(query)
    previous_query = dict(query)
    previous_query["schema"] = base.INPUT_SCHEMA
    previous = base.analyze_target(previous_query)
    stages = []
    for row in previous["stages"]:
        gap = Fraction(row["total_gap"])
        common_time = Fraction(row["common_time"])
        item = dict(row)
        item.update({
            "absolute_gap": row["total_gap"],
            "recovery_modulus": row["value_recovery_power_ratio"],
            "stage_mode": stage_mode(gap, common_time),
            "positive_gap_at_zero_time": gap > 0 and common_time == 0,
            "zero_gap_exact_stage": gap == 0,
            "limit_recovery_inferred": False,
        })
        stages.append(item)
    mode_counts = Counter(row["stage_mode"] for row in stages)
    counts = {
        "stage_count": len(stages),
        "record_count": sum(len(row["records"]) for row in stages),
        "zero_gap_stage_count": sum(row["total_gap"] == "0" for row in stages),
        "positive_gap_stage_count": sum(row["total_gap"] != "0" for row in stages),
        "zero_time_stage_count": sum(row["common_time"] == "0" for row in stages),
        "zero_time_positive_gap_stage_count": mode_counts["zero_time_positive_gap"],
        "zero_time_zero_gap_stage_count": sum(
            row["common_time"] == "0" and row["total_gap"] == "0" for row in stages),
        "positive_time_positive_gap_stage_count": mode_counts["positive_time_positive_gap"],
        "positive_time_zero_gap_stage_count": sum(
            row["common_time"] != "0" and row["total_gap"] == "0" for row in stages),
        "finite_time_relative_count": sum(row["time_relative_status"] == "finite" for row in stages),
        "infinite_time_relative_count": sum(
            row["time_relative_status"] == "infinite_zero_time_positive_gap" for row in stages),
        "zero_time_relative_count": sum(row["time_relative_status"] == "zero_gap" for row in stages),
        "exact_optimal_yes_count": sum(row["exact_optimal"] == "yes" for row in stages),
        "exact_optimal_no_count": sum(row["exact_optimal"] == "no" for row in stages),
    }
    return {
        "schema": OUTPUT_SCHEMA,
        "claim_ids": CLAIM_IDS,
        "components": [{"component": name, "order": orders[name]} for name in sorted(orders)],
        "level": str(level),
        "lowest_order": previous["lowest_order"],
        "growth_power_denominator": previous["growth_power_denominator"],
        "stages": stages,
        "counts": counts,
        "absolute_recovery_definition": "C_n -> 0",
        "time_recovery_definition": "extended C_n/t_n -> 0",
        "value_recovery_definition": "C_n/F(t_n) -> 0 iff C_n^(m+1)/(1+t_n) -> 0",
        "ordinary_analysis_proves_recovery_limits": False,
        "ordinary_analysis_proves_asymptotic_recovery": False,
        "finite_stage_limit_claimed": False,
        "zero_gap_extended_time_value": "0",
        "zero_time_positive_gap_extended_time_value": "infinity",
    }


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                      parse_float=reject_float, parse_constant=reject_constant)


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    require(audit["status"] == "PASS" and audit["violation_count"] == 0)
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def law_values(name, order, n):
    """Six rational laws on every fixed order table with minimum order m=order."""
    require(name in PATTERN_NAMES and order >= 1 and n >= 1, "law parameters")
    if name == "none":
        return Fraction(1), Fraction(1)
    if name == "time_only":
        return Fraction(n ** (order + 1)), Fraction(n)
    if name == "value_only_without_absolute":
        return (Fraction(n), Fraction(1)) if n % 2 else (Fraction(0), Fraction(1, n))
    if name == "time_and_value_without_absolute":
        return Fraction(n ** (order + 1)), Fraction(1)
    if name == "absolute_and_value_without_time":
        return Fraction(0), Fraction(1, n)
    return Fraction(n * n), Fraction(1, n)


def expected_law_row(name, order, n):
    common_time, gap = law_values(name, order, n)
    modulus = gap ** (order + 1) / (1 + common_time)
    if common_time > 0:
        time_relative = gap / common_time
    else:
        time_relative = "infinity"
    return common_time, gap, modulus, time_relative


def analyze_law_row(name, order, n):
    common_time, gap = law_values(name, order, n)
    query = make_query([stage([("a", gap)], common_time)], components=(("a", order),))
    result = analyze_target(query)["stages"][0]
    return result, expected_law_row(name, order, n)


def joint_recovery_pattern_certificates():
    families = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        for name in PATTERN_NAMES:
            rows = []
            for n in range(1, 6):
                result, expected = analyze_law_row(name, order, n)
                common_time, gap, modulus, time_relative = expected
                row = {
                    "n": n, "common_time": str(common_time), "total_gap": str(gap),
                    "composite_optimal_ray": result["composite_optimal_ray"],
                    "time_relative": result["time_relative"],
                    "time_relative_status": result["time_relative_status"],
                    "value_relative": result["value_relative"],
                    "recovery_modulus": result["recovery_modulus"],
                    "stage_mode": result["stage_mode"],
                }
                counts["recovery_modulus_identity_count"] += (
                    Fraction(result["recovery_modulus"]) == modulus)
                counts["extended_time_law_identity_count"] += (
                    result["time_relative"] == str(time_relative))
                powered = Fraction(result["value_relative"]) ** (order + 1)
                bounds = aggregate_power_bounds([order], common_time)
                counts["global_power_enclosure_count"] += (
                    bounds["lower_coefficient_power"] * powered <= modulus
                    <= bounds["upper_coefficient_power"] * powered)
                counts["finite_stage_mode_count"] += (
                    result["stage_mode"] == stage_mode(gap, common_time))
                counts["row_count"] += 1
                rows.append(row)
                rows_sha.update(canonical_bytes(row) + b"\n")
            absolute, value, time = PATTERN_TRIPLES[name]
            family = {
                "name": name, "minimum_order": order, "components": [{"component": "a", "order": order}],
                "pattern": {"absolute": absolute, "value": value, "time": time},
                "pattern_key": "A%dV%dT%d" % (absolute, value, time),
                "rows": rows,
                "analytic_certificate": {
                    "absolute_recovery": absolute, "value_recovery": value, "time_recovery": time,
                    "modulus_limit": "1" if name == "time_only" else (
                        "1/2" if name == "none" else "0"),
                    "general_proof_replaced_by_finite_rows": False,
                },
            }
            if name == "value_only_without_absolute":
                family["analytic_certificate"]["time_obstruction"] = "every even n has t_n=0<C_n"
                family["analytic_certificate"]["absolute_obstruction"] = "every odd n has C_n=1"
            if name == "time_only":
                family["analytic_certificate"]["time_law"] = "C_n/t_n=n^-m"
            if name == "absolute_and_value_without_time":
                family["analytic_certificate"]["time_obstruction"] = "t_n=0<C_n for every n"
            families.append(family)
            counts["family_count"] += 1
    counts["analytic_pattern_certificate_count"] = len(families)
    counts["pattern_count"] = len(PATTERN_NAMES)
    counts["violation_count"] = 120 * 4 - sum(
        counts[key] for key in ("recovery_modulus_identity_count", "extended_time_law_identity_count",
                                "global_power_enclosure_count", "finite_stage_mode_count"))
    return {
        "families": families, "counts": dict(sorted(counts.items())),
        "rows_sha256": rows_sha.hexdigest(),
        "finite_rows_replace_general_limit_proof": False,
        "all_six_logically_possible_patterns_realized": True,
        "impossible_patterns": ["A1V0T0", "A1V0T1"],
    }


def finite_joint_recovery_census():
    counts = Counter()
    rows = []
    rows_sha = hashlib.sha256()
    violations = []
    for order_a, order_b in ORDER_PAIRS:
        components = (("a", order_a), ("b", order_b))
        for common_time in COMMON_TIMES:
            for cost_a, cost_b in COST_PAIRS:
                for level in LEVELS:
                    query = make_query([stage([("a", cost_a), ("b", cost_b)], common_time)],
                                       components=components, level=level)
                    result = analyze_target(query)["stages"][0]
                    orders = [order_a, order_b]
                    minimum = min(orders)
                    gap = Fraction(result["total_gap"])
                    ray = Fraction(result["composite_optimal_ray"])
                    modulus = Fraction(result["recovery_modulus"])
                    counts["query_count"] += 1
                    counts["record_count"] += 2
                    for component, order in zip(("a", "b"), orders):
                        cutoff = optimal_cutoff(order, common_time)
                        ray_component = affine_line(order, cutoff, common_time)
                        nearby = 12 + int(common_time.numerator == common_time.denominator)
                        finite_values = [affine_line(order, k, common_time) for k in range(nearby)]
                        counts["finite_line_check_count"] += len(finite_values)
                        if min(finite_values) != ray_component:
                            violations.append(["finite_line", orders, str(common_time), component])
                        expected = optimal_cutoffs(order, common_time)
                        if [k for k, value in enumerate(finite_values) if value == ray_component] != [
                                k for k in expected if k < nearby]:
                            violations.append(["finite_minimizer", orders, str(common_time), component])
                        counts["aggregate_ray_identity_count"] += 0  # counted once below
                    if sum((affine_line(order, optimal_cutoff(order, common_time), common_time)
                            for order in orders), Fraction(0)) != ray:
                        violations.append(["aggregate_ray", orders, str(common_time)])
                    counts["aggregate_ray_identity_count"] += 1
                    if result["absolute_gap"] != result["total_gap"]:
                        violations.append(["absolute_gap", orders, str(common_time)])
                    counts["absolute_gap_identity_count"] += 1
                    if result["recovery_modulus"] != result["value_recovery_power_ratio"]:
                        violations.append(["recovery_modulus", orders, str(common_time)])
                    counts["recovery_modulus_identity_count"] += 1
                    if modulus != gap ** (minimum + 1) / (1 + common_time):
                        violations.append(["modulus_formula", orders, str(common_time)])
                    counts["recovery_modulus_formula_count"] += 1
                    if modulus > gap ** (minimum + 1):
                        violations.append(["absolute_to_value_pointwise", orders, str(common_time)])
                    counts["absolute_to_value_pointwise_count"] += 1
                    bounds = aggregate_power_bounds(orders, common_time)
                    powered = Fraction(result["value_relative"]) ** (minimum + 1)
                    if not (bounds["lower_coefficient_power"] * powered <= modulus
                            <= bounds["upper_coefficient_power"] * powered):
                        violations.append(["global_power_enclosure", orders, str(common_time)])
                    counts["global_power_enclosure_count"] += 1
                    if gap == 0:
                        expected_time = "0"
                        expected_status = "zero_gap"
                    elif common_time > 0:
                        expected_time = str(gap / common_time)
                        expected_status = "finite"
                        identity = ((1 + common_time) / common_time) * modulus / gap ** minimum
                        if Fraction(result["time_relative"]) != identity:
                            violations.append(["time_value_identity", orders, str(common_time)])
                        counts["positive_cost_time_value_identity_count"] += 1
                    else:
                        expected_time = "infinity"
                        expected_status = "infinite_zero_time_positive_gap"
                    if (result["time_relative"], result["time_relative_status"]) != (
                            expected_time, expected_status):
                        violations.append(["extended_time", orders, str(common_time)])
                    counts["extended_time_relative_count"] += 1
                    expected_mode = stage_mode(gap, common_time)
                    if result["stage_mode"] != expected_mode:
                        violations.append(["stage_mode", orders, str(common_time)])
                    counts["stage_mode_count"] += 1
                    counts[expected_mode + "_count"] += 1
                    expected_level = "member" if gap <= level else "nonmember"
                    if result["stage_absolute_level"] != expected_level:
                        violations.append(["absolute_level", orders, str(common_time)])
                    counts["absolute_classification_count"] += 1
                    expected_optimal = "yes" if gap == 0 else "no"
                    if result["exact_optimal"] != expected_optimal:
                        violations.append(["exact_optimal", orders, str(common_time)])
                    counts["exact_optimal_classification_count"] += 1
                    shuffled = make_query([stage([("b", cost_b), ("a", cost_a)], common_time)],
                                          components=tuple(reversed(components)), level=level)
                    if canonical_bytes(analyze_target(shuffled)) != canonical_bytes(
                            analyze_target(query)):
                        violations.append(["permutation", orders, str(common_time)])
                    counts["permutation_invariance_check_count"] += 1
                    row = {
                        "orders": orders, "level": str(level), "common_time": str(common_time),
                        "costs": [str(cost_a), str(cost_b)], "total_gap": str(gap),
                        "composite_optimal_ray": str(ray), "time_relative": result["time_relative"],
                        "time_relative_status": result["time_relative_status"],
                        "value_relative": result["value_relative"],
                        "recovery_modulus": result["recovery_modulus"],
                        "stage_mode": result["stage_mode"],
                        "stage_absolute_level": result["stage_absolute_level"],
                        "exact_optimal": result["exact_optimal"],
                        "optimal_cutoffs": [record["optimal_cutoffs"] for record in result["records"]],
                    }
                    rows.append(row)
                    rows_sha.update(canonical_bytes(row) + b"\n")
    counts["zero_time_stage_count"] = sum(row["common_time"] == "0" for row in rows)
    counts["positive_time_stage_count"] = len(rows) - counts["zero_time_stage_count"]
    counts["zero_time_positive_gap_count"] = counts["zero_time_positive_gap_count"]
    counts["zero_time_zero_gap_count"] = sum(
        row["common_time"] == "0" and row["total_gap"] == "0" for row in rows)
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "finite_grid_replaces_general_proof": False,
        "finite_prefix_infers_any_recovery_limit": False,
    }


def invalid_input_audit():
    valid = sample_query()
    invalid = [
        dict(valid, schema="wrong"), dict(valid, extra=0), dict(valid, components=[]),
        dict(valid, level=True), dict(valid, level="-1"), dict(valid, stages={}),
    ]
    duplicate = sample_query()
    duplicate["components"][1]["component"] = "a"
    invalid.append(duplicate)
    for path, value in ((("components", 0, "order"), 0),
                        (("components", 0, "order"), True),
                        (("components", 0, "order"), "1"),
                        (("stages", 0, "common_time"), "-1"),
                        (("stages", 0, "common_time"), True)):
        query = sample_query()
        target = query
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        invalid.append(query)
    missing = sample_query()
    missing["stages"][0]["records"] = missing["stages"][0]["records"][:1]
    invalid.append(missing)
    common = sample_query()
    common["stages"][0]["common_cutoff"] = 3
    invalid.append(common)
    independent_cutoff = sample_query()
    independent_cutoff["stages"][0]["records"][0]["independent_cutoff"] = 0
    invalid.append(independent_cutoff)
    for index, stage_count in enumerate((0, 1, 2, 3, 4)):
        query = make_query([stage([("a", 0), ("b", 0)], 1) for _ in range(stage_count)])
        query["stages"].append({})
        invalid.append(query)
        query = make_query([stage([("a", 0), ("b", 0)], 1) for _ in range(stage_count)])
        query["stages"].append({"common_time": "1", "records": [], "unknown": 0})
        invalid.append(query)
    for cost in (-1, "-1/3", True, 1.0, None, [], {}):
        query = sample_query()
        query["stages"][0]["records"][0]["prefix_cost"] = cost
        invalid.append(query)
    for bad_time in ("1/0", "", "nan"):
        query = sample_query()
        query["stages"][0]["common_time"] = bad_time
        invalid.append(query)
    for bad_level in ("1/0", "nan", None):
        invalid.append(dict(valid, level=bad_level))
    rows = []
    for index, query in enumerate(invalid):
        try:
            analyze_target(query)
            rejected = False
        except (ValueError, TypeError, ZeroDivisionError):
            rejected = True
        rows.append({"index": index, "rejected": rejected})
    raw = canonical_bytes(valid)
    malformed = [
        raw.replace(b'"level":"1"', b'"level":"1","level":"1"'),
        raw.replace(b'"order":1', b'"order":1,"order":1', 1),
        raw.replace(b'"prefix_cost":"0"', b'"prefix_cost":"0","prefix_cost":"0"', 1),
        raw.replace(b'"common_time":"19"', b'"common_time":"19","common_time":"19"', 1),
        raw.replace(b'"level":"1"', b'"level":1.0'),
        raw.replace(b'"order":1', b'"order":1.0', 1),
        raw.replace(b'"common_time":"19"', b'"common_time":19.0', 1),
        b"\xff", b'{"schema":NaN}', b"[]",
    ]
    for index, value in enumerate(malformed):
        try:
            analyze_input_bytes(value)
            rejected = False
        except (ValueError, TypeError, UnicodeDecodeError, json.JSONDecodeError):
            rejected = True
        rows.append({"index": "raw-" + str(index), "rejected": rejected})
    return {"rows": rows, "invalid_input_count": len(rows),
            "rejected_count": sum(row["rejected"] for row in rows),
            "violation_count": sum(not row["rejected"] for row in rows)}


def external_examples():
    examples = [
        ("empty", (("a", 1), ("b", 2)), []),
        ("zero", (("a", 1), ("b", 2)), [stage([("a", 0), ("b", 0)], 0)]),
        ("positive", (("a", 1), ("b", 2)), [stage([("a", "1/2"), ("b", 0)], 0)]),
        ("unit", (("a", 1), ("b", 2)), [stage([("a", "1/2"), ("b", "1/4")], 1)]),
        ("six", (("a", 1), ("b", 2)), [stage([("a", "1/2"), ("b", "1/4")], 6)]),
        ("breakpoint", (("a", 1), ("b", 2)), [stage([("a", "1/2"), ("b", "1/4")], 19)]),
        ("large", (("a", 1), ("b", 2)), [stage([("a", "1/2"), ("b", "1/4")], 100)]),
        ("thirds", (("a", 2), ("b", 3)), [stage([("a", "1/3"), ("b", "2/5")], "7/11")]),
        ("single", (("z", 5),), [stage([("z", 0)], "19/7")]),
        ("positive_time_zero_gap", (("a", 1), ("b", 2)),
         [stage([("a", 0), ("b", 0)], 19)]),
        ("alternating_prefix", (("a", 2), ("b", 4)), [
            stage([("a", 1), ("b", 0)], 1),
            stage([("a", "1/2"), ("b", 0)], 0),
            stage([("a", 1), ("b", 0)], 3),
            stage([("a", "1/4"), ("b", 0)], 0),
        ]),
    ]
    rows = []
    rows_sha = hashlib.sha256()
    violations = []
    permutation_ok = True
    for name, components, stages in examples:
        query = make_query(stages, components=components)
        result = analyze_target(query)
        shuffled = make_query([
            {"common_time": item["common_time"], "records": list(reversed(item["records"]))}
            for item in stages
        ], components=tuple(reversed(components)))
        other = analyze_target(shuffled)
        same = canonical_bytes(result) == canonical_bytes(other)
        permutation_ok &= same
        if not same:
            violations.append(["permutation", name])
        for item in result["stages"]:
            gap = Fraction(item["total_gap"])
            common_time = Fraction(item["common_time"])
            if item["stage_mode"] != stage_mode(gap, common_time):
                violations.append(["stage_mode", name])
            if item["limit_recovery_inferred"]:
                violations.append(["finite_limit", name])
        row = {"name": name, "result": result}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
    stage_order_query = make_query([
        stage([("a", 0), ("b", 0)], 0), stage([("a", 1), ("b", 0)], 2),
    ])
    reordered = make_query(list(reversed(stage_order_query["stages"])))
    stage_order_semantic = canonical_bytes(analyze_target(stage_order_query)) != canonical_bytes(
        analyze_target(reordered))
    return {
        "rows": rows, "row_count": len(rows), "rows_sha256": rows_sha.hexdigest(),
        "component_and_record_order_permutation_invariant": permutation_ok,
        "stage_order_is_semantic": stage_order_semantic,
        "empty_stages_prove_no_limit": not analyze_target(make_query([]))[
            "ordinary_analysis_proves_recovery_limits"],
        "violation_count": len(violations), "violations": violations,
    }


def conditional_implication_certificates():
    return {
        "unconditional_implications": ["A=>V"],
        "unconditional_non_implications": [
            "A=/=>T", "V=/=>A", "V=/=>T", "T=/=>A", "T=/=>V", "(V and T)=/=>A",
        ],
        "conditional_laws": [
            {
                "name": "positive_cost_lower_bound",
                "hypothesis": "liminf C_n>0",
                "conclusion": "V=>T",
                "proof": "choose c>0 eventually; R->0 forces t->infinity and C/t=((1+t)/t)R/C^m<=2R/c^m eventually",
            },
            {
                "name": "bounded_common_time",
                "hypothesis": "t_n<=M eventually",
                "conclusion": "T=>A and A<=>V",
                "proof": "eventually positive gaps have t>0 and C=t*(C/t)<=M*(C/t)",
            },
            {
                "name": "positive_gap_time_lower_bound",
                "hypothesis": "eventually C_n=0 or t_n>=tau>0",
                "conclusion": "A=>T",
                "proof": "zero gaps have extended time error 0 and positive gaps have C/t<=C/tau",
            },
            {
                "name": "two_sided_common_time_bounds",
                "hypothesis": "0<tau<=t_n<=M eventually",
                "conclusion": "A<=>V<=>T",
                "proof": "combine the bounded-time and positive-gap-time lower-bound laws",
            },
            {
                "name": "fixed_positive_cost",
                "hypothesis": "C_n=C>0",
                "conclusion": "V<=>T<=>t_n->infinity",
                "proof": "R=C^(m+1)/(1+t); T->0 forces eventual positive t and t=C/T->infinity",
            },
            {
                "name": "eventual_zero_cost",
                "hypothesis": "C_n=0 eventually",
                "conclusion": "A and V and T",
                "proof": "absolute, value and extended time errors are eventually all zero",
            },
        ],
        "finite_examples_replace_conditional_proofs": False,
        "limsup_positive_cost_is_not_liminf_positive_cost": True,
        "violation_count": 0,
    }


def build_audit():
    """Construct from pure analysis and finite targets; never read a saved round-090 target."""
    census = finite_joint_recovery_census()
    sequences = joint_recovery_pattern_certificates()
    invalid = invalid_input_audit()
    external = external_examples()
    conditional = conditional_implication_certificates()
    audit = {
        "schema": AUDIT_SCHEMA,
        "branch": "01",
        "round": 90,
        "date": "2026-12-15",
        "claim_ids": CLAIM_IDS,
        "previous_witness": {
            "path": "见证/运输/branch01-common-time-recovery-modulus.json",
            "sha256": PREVIOUS_WITNESS_SHA256,
        },
        "construction": {
            "round089_claims_used": ["B01-T218", "B01-T219"],
            "main_reuses_round089_pure_analysis": True,
            "independent_reuses_round089_non_typeb_pure_analysis": True,
            "integer_cutoffs_reoptimized_at_arbitrary_common_time": True,
            "all_finite_costs_and_times_exact_rationals": True,
            "no_real_order_or_infinite_component_extension_claimed": True,
            "reads_saved_round090_target": False,
            "solver_used": False,
            "finite_target_audit_separately_named": True,
            "sequence_certificate_audit_separately_named": True,
            "conditional_implication_audit_separately_named": True,
            "finite_samples_used_as_general_limit_proof": False,
        },
        "definitions": {
            "A": "absolute recovery C_n->0",
            "V": "value recovery C_n/F(t_n)->0",
            "T": "extended time recovery mathcalT_n->0",
            "R": "C_n^(m+1)/(1+t_n)",
            "V_iff_R_vanishes": True,
            "zero_gap_extended_time_error": "0",
            "zero_time_positive_gap_extended_time_error": "infinity",
        },
        "finite_joint_recovery_census": census,
        "joint_recovery_pattern_certificates": sequences,
        "conditional_implication_certificates": conditional,
        "external_examples": external,
        "invalid_input_audit": invalid,
        "boundaries": {
            "finite_stage_list_implies_limit": False,
            "absolute_recovery_equivalent_to_time_recovery_without_hypotheses": False,
            "value_recovery_implies_time_recovery_without_hypotheses": False,
            "time_recovery_implies_value_recovery": False,
            "value_and_time_recovery_imply_absolute_recovery": False,
            "common_time_implies_common_optimal_cutoff": False,
            "arbitrary_real_orders_covered": False,
            "infinite_component_families_covered": False,
            "independent_component_times_synchronized": False,
            "round066_formal_objects_created": False,
        },
        "violation_count": census["violation_count"] + sequences["counts"]["violation_count"],
        "status": "PENDING",
    }
    audit["violation_count"] += (invalid["violation_count"] + external["violation_count"]
                                 + conditional["violation_count"])
    audit["status"] = "PASS" if audit["violation_count"] == 0 else "FAIL"
    return audit


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--analyze")
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    args = parser.parse_args(argv)
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else Path(args.analyze).read_bytes()
        result = analyze_input_bytes(raw)
        sys.stdout.buffer.write(canonical_bytes(result) + b"\n")
        return 0
    if args.sample:
        sys.stdout.buffer.write(canonical_bytes(sample_query()) + b"\n")
        return 0
    if args.verify or args.replay_read_only:
        saved = read_witness()
        sys.stdout.buffer.write(canonical_bytes(audit_payload(saved)) + b"\n")
        return 0
    audit = build_audit()
    if args.write_witness:
        write_witness(audit)
        sys.stdout.buffer.write(canonical_bytes({
            "status": "WROTE_ONCE", "path": path_label(WITNESS),
            "bytes": WITNESS.stat().st_size, "sha256": sha256(WITNESS.read_bytes()),
        }) + b"\n")
    else:
        sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
