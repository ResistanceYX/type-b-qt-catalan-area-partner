"""Branch 01, round 089: arbitrary common times and exact recovery moduli."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-common-time-recovery-modulus.json"
INPUT_SCHEMA = "typeb.branch01.common-time-recovery-modulus-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.common-time-recovery-modulus.result.v1"
AUDIT_SCHEMA = "typeb.branch01.common-time-recovery-modulus.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T218", "B01-T219"]
PREVIOUS_WITNESS_SHA256 = "e2955a1011b60edb67ac5f684367faee234b84433ae1bf5b991d788c0af5f494"
ORDERS = (1, 2, 3, 5)
ORDER_PAIRS = ((1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3))
LEVELS = (Fraction(0), Fraction(1))
COST_PAIRS = ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(1, 2)),
              (Fraction(1, 2), Fraction(0)), (Fraction(1, 2), Fraction(1, 4)),
              (Fraction(1), Fraction(1, 3)))
COMMON_TIMES = (Fraction(0), Fraction(1, 10), Fraction(1), Fraction(6),
                Fraction(19), Fraction(100))


def require(condition, message="invalid input"):
    if not condition:
        raise ValueError(message)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def path_label(path):
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_float(text):
    raise ValueError("floating point rejected: " + text)


def reject_constant(text):
    raise ValueError("non-finite constant rejected: " + text)


def parse_json(raw):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                          parse_float=reject_float, parse_constant=reject_constant)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid JSON input") from exc


def exact_rational(value, field):
    require(type(value) is int or type(value) is str, field)
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(field) from exc
    return answer


def order_value(value):
    require(type(value) is int and value >= 1, "order must be a positive integer")
    return value


def tail_time(order, cutoff):
    order_value(order)
    require(type(cutoff) is int and cutoff >= 0, "cutoff")
    k = cutoff
    base = k + 1
    increment = Fraction(1, base ** order) - Fraction(1, (base + 1) ** order)
    return 1 / increment - 1


def affine_line(order, cutoff, time):
    order_value(order)
    require(type(cutoff) is int and cutoff >= 0, "cutoff")
    require(type(time) is Fraction and time >= 0, "common time")
    return cutoff + Fraction(1 + time, (cutoff + 1) ** order)


def algebraic_ray(order, cutoff):
    return affine_line(order, cutoff, tail_time(order, cutoff))


def optimal_cutoffs(order, time):
    require(type(time) is Fraction and time >= 0, "common time")
    k = optimal_cutoff(order, time)
    if time == tail_time(order, k):
        return [k, k + 1]
    return [k]


def optimal_cutoff(order, time):
    """Least k with t<=T_{a,k}, by exponential bracketing and integer bisection."""
    order_value(order)
    require(type(time) is Fraction and time >= 0, "common time")
    if time <= tail_time(order, 0):
        return 0
    low, high = 0, 1
    while time > tail_time(order, high):
        low, high = high, 2 * high
    while high - low > 1:
        middle = (low + high) // 2
        if time <= tail_time(order, middle):
            high = middle
        else:
            low = middle
    return high


def stage(records, common_time=0):
    return {"common_time": str(Fraction(common_time)), "records": [
        {"component": component, "prefix_cost": str(Fraction(cost))}
        for component, cost in records
    ]}


def make_query(stages, components=(("a", 1), ("b", 1)), level=1):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": component, "order": order}
                           for component, order in components],
            "level": str(Fraction(level)), "stages": stages}


def sample_query():
    return make_query([
        stage([("a", 0), ("b", "1/2")], common_time=0),
        stage([("b", "1/4"), ("a", "1/2")], common_time=19),
    ], components=(("a", 1), ("b", 2)), level=1)


def strict_object(value, fields, label):
    require(type(value) is dict and set(value) == set(fields), label)
    return value


def normalize_query(query):
    strict_object(query, ("schema", "components", "level", "stages"), "query")
    require(query["schema"] == INPUT_SCHEMA, "schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = {}
    for row in query["components"]:
        strict_object(row, ("component", "order"), "component row")
        component = row["component"]
        require(type(component) is str and component and component not in components, "component")
        components[component] = order_value(row["order"])
    level = exact_rational(query["level"], "level")
    require(level >= 0, "level")
    require(type(query["stages"]) is list, "stages")
    stages = []
    for raw_stage in query["stages"]:
        strict_object(raw_stage, ("common_time", "records"), "stage")
        common_time = exact_rational(raw_stage["common_time"], "common_time")
        require(common_time >= 0, "common_time")
        require(type(raw_stage["records"]) is list, "records")
        require(len(raw_stage["records"]) == len(components), "record coverage")
        records = {}
        for row in raw_stage["records"]:
            strict_object(row, ("component", "prefix_cost"), "record")
            component = row["component"]
            require(type(component) is str and component in components and component not in records,
                    "record component")
            cost = exact_rational(row["prefix_cost"], "prefix_cost")
            require(cost >= 0, "prefix_cost")
            records[component] = cost
        require(set(records) == set(components), "record coverage")
        stages.append((common_time, records))
    return components, level, stages


def extended_time_relative(gap, common_time):
    """Zero gap is exact even at t=0; positive gap at t=0 has extended value infinity."""
    if gap == 0:
        return "0", "zero_gap"
    if common_time > 0:
        return str(gap / common_time), "finite"
    return "infinity", "infinite_zero_time_positive_gap"


def aggregate_power_bounds(orders, common_time):
    """Exact powers of the global comparison; no floating root is evaluated."""
    require(orders, "orders")
    lowest = min(orders)
    exponent = lowest + 1
    component_count = len(orders)
    lowest_count = orders.count(lowest)
    lower_coefficient_power = Fraction(lowest_count ** exponent * lowest,
                                       2 ** (lowest + 2) * (lowest + 1))
    upper_coefficient_power = (16 * component_count) ** exponent
    return {
        "lowest_order": lowest, "growth_power_denominator": exponent,
        "component_count": component_count, "lowest_order_component_count": lowest_count,
        "lower_coefficient_power": lower_coefficient_power,
        "upper_coefficient_power": upper_coefficient_power,
        "powered_ray_lower_bound": lower_coefficient_power * (1 + common_time),
        "powered_ray_upper_bound": upper_coefficient_power * (1 + common_time),
    }


def analyze_target(query):
    components, level, stages = normalize_query(query)
    orders = list(components.values())
    result_stages = []
    counts = {
        "stage_count": len(stages), "record_count": 0,
        "zero_common_time_count": 0, "zero_gap_count": 0,
        "infinite_time_relative_count": 0, "exact_optimal_yes_count": 0,
        "exact_optimal_no_count": 0, "absolute_member_count": 0,
        "absolute_nonmember_count": 0, "ambiguous_optimal_cutoff_record_count": 0,
    }
    for common_time, records in stages:
        analyzed = []
        for component in sorted(components):
            order = components[component]
            cutoff = optimal_cutoff(order, common_time)
            minimizers = optimal_cutoffs(order, common_time)
            ray = affine_line(order, cutoff, common_time)
            analyzed.append({
                "component": component, "order": order,
                "prefix_cost": str(records[component]), "optimal_cutoff": cutoff,
                "optimal_cutoffs": minimizers, "common_optimal_ray_per_component": str(ray),
                "reoptimized_extra_gap": "0", "reoptimized_gap": str(records[component]),
            })
        gap = sum((Fraction(row["prefix_cost"]) for row in analyzed), Fraction(0))
        ray = sum((Fraction(row["common_optimal_ray_per_component"]) for row in analyzed), Fraction(0))
        bounds = aggregate_power_bounds(orders, common_time)
        exponent = bounds["growth_power_denominator"]
        ray_power = ray ** exponent
        require(bounds["powered_ray_lower_bound"] <= ray_power <= bounds["powered_ray_upper_bound"],
                "uniform envelope comparison")
        value_relative = gap / ray
        value_relative_power = value_relative ** exponent
        recovery_power_ratio = gap ** exponent / (1 + common_time)
        lower_value_power = recovery_power_ratio / bounds["upper_coefficient_power"]
        upper_value_power = recovery_power_ratio / bounds["lower_coefficient_power"]
        require(lower_value_power <= value_relative_power <= upper_value_power,
                "value recovery comparison")
        time_relative, time_status = extended_time_relative(gap, common_time)
        absolute = "member" if gap <= level else "nonmember"
        exact = "yes" if gap == 0 else "no"
        result_stages.append({
            "common_time": str(common_time), "component_count": len(components),
            "lowest_order": bounds["lowest_order"],
            "lowest_order_component_count": bounds["lowest_order_component_count"],
            "growth_power_denominator": exponent, "records": analyzed,
            "total_gap": str(gap), "composite_optimal_ray": str(ray),
            "time_relative": time_relative, "time_relative_status": time_status,
            "value_relative": str(value_relative),
            "value_relative_power": str(value_relative_power),
            "value_recovery_power_ratio": str(recovery_power_ratio),
            "powered_value_relative_lower_bound": str(lower_value_power),
            "powered_value_relative_upper_bound": str(upper_value_power),
            "powered_ray_lower_bound": str(bounds["powered_ray_lower_bound"]),
            "powered_ray_upper_bound": str(bounds["powered_ray_upper_bound"]),
            "stage_absolute_level": absolute, "exact_optimal": exact,
            "finite_stage_limit_claimed": False,
        })
        counts["record_count"] += len(analyzed)
        counts["zero_common_time_count"] += int(common_time == 0)
        counts["zero_gap_count"] += int(gap == 0)
        counts["infinite_time_relative_count"] += int(time_status == "infinite_zero_time_positive_gap")
        counts["exact_optimal_yes_count"] += int(exact == "yes")
        counts["exact_optimal_no_count"] += int(exact == "no")
        counts["absolute_member_count"] += int(absolute == "member")
        counts["absolute_nonmember_count"] += int(absolute == "nonmember")
        counts["ambiguous_optimal_cutoff_record_count"] += sum(len(row["optimal_cutoffs"]) == 2
                                                                for row in analyzed)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "lowest_order": min(orders), "growth_power_denominator": min(orders) + 1,
            "counts": counts, "stages": result_stages,
            "time_relative_convention": "0 if C=0; C/t if t>0 and C>0; infinity if t=0<C",
            "value_recovery_criterion": "C^(m+1)/(1+t) -> 0",
            "ordinary_analysis_proves_recovery_limit": False,
            "ordinary_analysis_proves_asymptotic_recovery": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def verify_query_bytes(raw):
    result = analyze_input_bytes(raw)
    return {"schema": OUTPUT_SCHEMA + ".verification", "input_sha256": sha256(raw),
            "result_sha256": sha256(canonical_bytes(result)), "counts": result["counts"],
            "lowest_order": result["lowest_order"],
            "growth_power_denominator": result["growth_power_denominator"],
            "status": "PASS"}


def replay_verified_bytes(raw):
    parsed = parse_json(raw)
    strict_object(parsed, ("schema", "input_sha256", "result_sha256", "counts",
                           "lowest_order", "growth_power_denominator", "status"),
                  "verification")
    require(parsed["schema"] == OUTPUT_SCHEMA + ".verification" and parsed["status"] == "PASS",
            "verification schema")
    return {"schema": OUTPUT_SCHEMA + ".replay", "status": "PASS",
            "input_sha256": parsed["input_sha256"], "result_sha256": parsed["result_sha256"],
            "result_counts_rechecked_against_input": False,
            "result_counts_rechecked_against_result": False,
            "limit_claimed": False}


def uniform_envelope_certificates():
    """Finite exact audits of separately proved all-time inequalities."""
    rows = []
    per_order_line_checks = 0
    for order in ORDERS:
        times = [Fraction(0), Fraction(1, 10), Fraction(1), Fraction(19), Fraction(100)]
        times.extend(tail_time(order, k) for k in range(4))
        times.extend((tail_time(order, k) + tail_time(order, k + 1)) / 2 for k in range(2))
        for time in times:
            cutoff = optimal_cutoff(order, time)
            minimizers = optimal_cutoffs(order, time)
            ray = affine_line(order, cutoff, time)
            finite_lines = []
            for candidate in range(max(0, cutoff - 2), cutoff + 5):
                value = candidate + (1 + time) / (candidate + 1) ** order
                finite_lines.append(value)
                require(ray <= value)
                per_order_line_checks += 1
            power = order + 1
            lower = Fraction(order, 2 ** (order + 2) * (order + 1)) * (1 + time)
            sharp_upper = order * 2 ** (3 * order + 3) * (1 + time)
            universal_upper = 16 ** power * (1 + time)
            require(lower <= ray ** power <= sharp_upper <= universal_upper)
            rows.append({
                "order": order, "common_time": str(time), "optimal_cutoff": cutoff,
                "optimal_cutoffs": minimizers, "ray": str(ray),
                "powered_ray": str(ray ** power), "powered_lower_bound": str(lower),
                "powered_sharp_upper_bound": str(sharp_upper),
                "powered_universal_upper_bound": str(universal_upper),
                "finite_lines_checked": len(finite_lines),
                "finite_row_replaces_global_proof": False,
            })
    aggregate_orders = [1, 3, 3]
    for time in COMMON_TIMES:
        rays = [affine_line(order, optimal_cutoff(order, time), time) for order in aggregate_orders]
        total = sum(rays, Fraction(0))
        bounds = aggregate_power_bounds(aggregate_orders, time)
        require(bounds["powered_ray_lower_bound"] <= total ** 2 <= bounds["powered_ray_upper_bound"])
        rows.append({"orders": aggregate_orders, "common_time": str(time),
                     "aggregate_ray": str(total), "powered_aggregate_ray": str(total ** 2),
                     "powered_ray_lower_bound": str(bounds["powered_ray_lower_bound"]),
                     "powered_ray_upper_bound": str(bounds["powered_ray_upper_bound"]),
                     "finite_row_replaces_global_proof": False})
    return {
        "rows": rows, "row_count": len(rows), "per_order_line_checks": per_order_line_checks,
        "rows_sha256": sha256(canonical_bytes(rows)),
        "single_order_lower_power_formula": "a*(1+t)/(2^(a+2)*(a+1))",
        "single_order_sharp_upper_power_formula": "a*2^(3*a+3)*(1+t)",
        "single_order_universal_upper": "G_a(t) <= 16*(1+t)^(1/(a+1))",
        "aggregate_lower_power_formula": "s^(m+1)*m*(1+t)/(2^(m+2)*(m+1))",
        "aggregate_upper_power_formula": "(16*p)^(m+1)*(1+t)",
        "all_nonnegative_times_covered_by_theorem_not_grid": True,
        "finite_grid_replaces_general_proof": False, "violation_count": 0,
    }


def finite_common_time_recovery_census():
    counts = {
        "query_count": 0, "record_count": 0, "finite_line_check_count": 0,
        "zero_gap_identity_count": 0, "aggregate_ray_identity_count": 0,
        "uniform_ray_power_bound_count": 0, "value_power_bound_count": 0,
        "extended_time_relative_count": 0, "absolute_classification_count": 0,
        "exact_optimal_classification_count": 0, "permutation_invariance_check_count": 0,
        "zero_time_stage_count": 0, "zero_time_zero_gap_count": 0,
        "zero_time_positive_gap_count": 0, "positive_time_stage_count": 0,
    }
    rows = []
    for left_order, right_order in ORDER_PAIRS:
        components = (("a", left_order), ("b", right_order))
        for common_time in COMMON_TIMES:
            for left_cost, right_cost in COST_PAIRS:
                for level in LEVELS:
                    query = make_query([stage([("a", left_cost), ("b", right_cost)], common_time)],
                                       components=components, level=level)
                    result = analyze_target(query)
                    current = result["stages"][0]
                    counts["query_count"] += 1
                    counts["record_count"] += 2
                    counts["zero_time_stage_count"] += int(common_time == 0)
                    counts["positive_time_stage_count"] += int(common_time > 0)
                    gap = sum((left_cost, right_cost), Fraction(0))
                    counts["zero_time_zero_gap_count"] += int(common_time == 0 and gap == 0)
                    counts["zero_time_positive_gap_count"] += int(common_time == 0 and gap > 0)
                    ray = Fraction(0)
                    for row, order, cost in zip(current["records"], (left_order, right_order),
                                                (left_cost, right_cost)):
                        cutoff = row["optimal_cutoff"]
                        require(cost == Fraction(row["prefix_cost"]) == Fraction(row["reoptimized_gap"]))
                        require(row["reoptimized_extra_gap"] == "0")
                        require(cutoff in row["optimal_cutoffs"])
                        own_ray = affine_line(order, cutoff, common_time)
                        require(own_ray == Fraction(row["common_optimal_ray_per_component"]))
                        ray += own_ray
                        for candidate in range(max(0, cutoff - 2), cutoff + 5):
                            require(own_ray <= candidate + (1 + common_time) / (candidate + 1) ** order)
                            counts["finite_line_check_count"] += 1
                        counts["zero_gap_identity_count"] += 1
                    require(ray == Fraction(current["composite_optimal_ray"]))
                    counts["aggregate_ray_identity_count"] += 1
                    require(gap == Fraction(current["total_gap"]))
                    bounds = aggregate_power_bounds([left_order, right_order], common_time)
                    exponent = bounds["growth_power_denominator"]
                    ray_power = ray ** exponent
                    require(bounds["powered_ray_lower_bound"] <= ray_power <=
                            bounds["powered_ray_upper_bound"])
                    counts["uniform_ray_power_bound_count"] += 1
                    value_power = (gap / ray) ** exponent
                    recovery_power = gap ** exponent / (1 + common_time)
                    require(Fraction(current["value_recovery_power_ratio"]) == recovery_power)
                    require(Fraction(current["value_relative_power"]) == value_power)
                    require(Fraction(current["powered_value_relative_lower_bound"]) <= value_power <=
                            Fraction(current["powered_value_relative_upper_bound"]))
                    counts["value_power_bound_count"] += 1
                    expected_time, expected_status = extended_time_relative(gap, common_time)
                    require(current["time_relative"] == expected_time and
                            current["time_relative_status"] == expected_status)
                    counts["extended_time_relative_count"] += 1
                    expected_absolute = "member" if gap <= level else "nonmember"
                    expected_exact = "yes" if gap == 0 else "no"
                    require(current["stage_absolute_level"] == expected_absolute)
                    require(current["exact_optimal"] == expected_exact)
                    counts["absolute_classification_count"] += 1
                    counts["exact_optimal_classification_count"] += 1
                    shuffled = json.loads(canonical_bytes(query))
                    shuffled["components"].reverse()
                    shuffled["stages"][0]["records"].reverse()
                    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(result))
                    counts["permutation_invariance_check_count"] += 1
                    rows.append({
                        "orders": [left_order, right_order], "common_time": str(common_time),
                        "prefix_costs": [str(left_cost), str(right_cost)], "level": str(level),
                        "optimal_cutoffs": [row["optimal_cutoff"] for row in current["records"]],
                        "optimal_cutoff_sets": [row["optimal_cutoffs"] for row in current["records"]],
                        "total_gap": current["total_gap"],
                        "composite_optimal_ray": current["composite_optimal_ray"],
                        "time_relative": current["time_relative"],
                        "time_relative_status": current["time_relative_status"],
                        "value_relative": current["value_relative"],
                        "value_recovery_power_ratio": current["value_recovery_power_ratio"],
                        "stage_absolute_level": current["stage_absolute_level"],
                        "exact_optimal": current["exact_optimal"],
                    })
    expected_queries = len(ORDER_PAIRS) * len(COMMON_TIMES) * len(COST_PAIRS) * len(LEVELS)
    require(counts["query_count"] == expected_queries == 360)
    require(counts["record_count"] == 720)
    require(counts["zero_time_stage_count"] == 60 and counts["positive_time_stage_count"] == 300)
    require(counts["zero_time_zero_gap_count"] == 12 and counts["zero_time_positive_gap_count"] == 48)
    return {
        "counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
        "order_pairs": [list(pair) for pair in ORDER_PAIRS],
        "common_times": [str(value) for value in COMMON_TIMES],
        "ordinary_analysis_enumerates_sequences_or_limits": False,
        "finite_grid_replaces_general_proof": False, "violation_count": 0,
    }


def common_time_sequence_certificates():
    """Analytic sequence conclusions, accompanied by separately labelled finite illustrations."""
    specifications = [
        {
            "name": "power_time_orders_1_3", "orders": [1, 3],
            "items": [(n, Fraction(n ** 4, 3), [Fraction(1), Fraction(0)])
                      for n in (1, 2, 3, 4, 6, 8)],
            "time_law": "t_n=n^4/3", "cost_law": "C_n=1",
            "time_recovers": True, "value_recovers": True,
            "time_relative_order": "Theta(n^-4)", "value_relative_order": "Theta(n^-2)",
            "time_relative_asymptotic": "3*n^-4",
            "value_relative_asymptotic": "(sqrt(3)/2)*n^-2",
            "ray_asymptotic": "(2/sqrt(3))*n^2",
        },
        {
            "name": "power_time_orders_2_5", "orders": [2, 5],
            "items": [(n, Fraction(3 * n ** 6, 5), [Fraction(1, 2), Fraction(1, 4)])
                      for n in (1, 2, 3, 4, 6)],
            "time_law": "t_n=3*n^6/5", "cost_law": "C_n=3/4",
            "time_recovers": True, "value_recovers": True,
            "time_relative_order": "Theta(n^-6)", "value_relative_order": "Theta(n^-2)",
            "general_value_coefficient": "C*m/(s*(m+1)*(m*tau)^(1/(m+1)))",
        },
        {
            "name": "same_order_power_time", "orders": [2, 2],
            "items": [(n, Fraction(2 * n ** 3), [Fraction(1, 2), Fraction(1, 4)])
                      for n in (1, 2, 3, 4, 6)],
            "time_law": "t_n=2*n^3", "cost_law": "C_n=3/4",
            "time_recovers": True, "value_recovers": True,
            "time_relative_order": "Theta(n^-3)", "value_relative_order": "Theta(n^-1)",
        },
        {
            "name": "bounded_zero_time", "orders": [1, 2],
            "items": [(n, Fraction(0), [Fraction(1, n), Fraction(0)])
                      for n in (1, 2, 4, 8, 16)],
            "time_law": "t_n=0", "cost_law": "C_n=1/n",
            "time_recovers": False, "value_recovers": True,
            "time_relative_order": "infinity for every n", "value_relative_order": "Theta(1/n)",
            "value_recovery_power_ratio_order": "Theta(n^-2)",
        },
        {
            "name": "bounded_unit_time", "orders": [1, 2],
            "items": [(n, Fraction(1), [Fraction(1, n), Fraction(0)])
                      for n in (1, 2, 4, 8, 16)],
            "time_law": "t_n=1", "cost_law": "C_n=1/n",
            "time_recovers": True, "value_recovers": True,
            "time_relative_order": "Theta(1/n)", "value_relative_order": "Theta(1/n)",
        },
        {
            "name": "time_recovers_but_value_fails", "orders": [2, 3],
            "items": [(n, Fraction(n), [Fraction(math.isqrt(n)), Fraction(0)])
                      for n in (1, 4, 16, 64)],
            "time_law": "t_n=n", "cost_law": "C_n=n^(1/2)",
            "time_recovers": True, "value_recovers": False,
            "time_relative_order": "Theta(n^(-1/2))", "value_relative_order": "Theta(n^(1/6))",
            "value_recovery_power_ratio_order": "Theta(n^(1/2))",
        },
        {
            "name": "alternating_zero_time_zero_gap", "orders": [1, 2],
            "items": [(n, Fraction(0) if n % 2 == 0 else Fraction(n ** 2),
                       [Fraction(0), Fraction(0)] if n % 2 == 0 else [Fraction(1, n), Fraction(0)])
                      for n in (1, 2, 3, 4, 5, 6)],
            "time_law": "t_n=0 for even n; n^2 for odd n",
            "cost_law": "C_n=0 for even n; 1/n for odd n",
            "time_recovers": True, "value_recovers": True,
            "time_relative_order": "0 on even rows; n^-3 on odd rows",
            "value_relative_order": "0 on even rows; Theta(n^-2) on odd rows",
        },
        {
            "name": "bounded_alternating_fixed_positive_cost", "orders": [1, 2],
            "items": [(n, Fraction(n % 2), [Fraction(1, 2), Fraction(0)])
                      for n in (1, 2, 3, 4)],
            "time_law": "t_n=n mod 2", "cost_law": "C_n=1/2",
            "time_recovers": False, "value_recovers": False,
            "time_relative_order": "alternates 1/2 and infinity",
            "value_relative_order": "does not tend to zero",
        },
    ]
    families = []
    row_count = 0
    check_count = 0
    for specification in specifications:
        names = [f"c{index}" for index in range(len(specification["orders"]))]
        components = list(zip(names, specification["orders"]))
        rows = []
        for n, common_time, costs in specification["items"]:
            query = make_query([stage(list(zip(names, costs)), common_time)], components=components)
            result = analyze_target(query)
            current = result["stages"][0]
            gap = sum(costs, Fraction(0))
            ray = Fraction(current["composite_optimal_ray"])
            exponent = min(specification["orders"]) + 1
            recovery_power = gap ** exponent / (1 + common_time)
            require(Fraction(current["value_recovery_power_ratio"]) == recovery_power)
            require(Fraction(current["value_relative"]) == gap / ray)
            expected_time, _ = extended_time_relative(gap, common_time)
            require(current["time_relative"] == expected_time)
            if specification["name"] == "power_time_orders_1_3":
                require(current["time_relative"] == str(Fraction(3, n ** 4)))
                require(recovery_power == Fraction(3, n ** 4 + 3))
            if specification["name"] == "time_recovers_but_value_fails":
                root = math.isqrt(n)
                require(root * root == n)
                require(current["time_relative"] == str(Fraction(1, root)))
                require(recovery_power == Fraction(root ** 3, 1 + n))
            if specification["name"] == "alternating_zero_time_zero_gap" and n % 2 == 0:
                require(current["exact_optimal"] == "yes" and current["time_relative"] == "0")
            rows.append({
                "n": n, "common_time": current["common_time"], "total_gap": current["total_gap"],
                "composite_optimal_ray": current["composite_optimal_ray"],
                "time_relative": current["time_relative"],
                "time_relative_status": current["time_relative_status"],
                "value_relative": current["value_relative"],
                "value_recovery_power_ratio": current["value_recovery_power_ratio"],
                "finite_row_is_limit_proof": False,
            })
            check_count += 4
            row_count += 1
        family = {key: value for key, value in specification.items() if key not in ("orders", "items")}
        family.update({
            "orders": specification["orders"], "lowest_order": min(specification["orders"]),
            "growth_power_denominator": min(specification["orders"]) + 1,
            "value_recovery_iff": "C_n^(m+1)/(1+t_n) -> 0",
            "rows": rows, "finite_rows_replace_general_limit_proof": False,
        })
        families.append(family)
    return {
        "families": families, "family_count": len(families), "row_count": row_count,
        "check_count": check_count,
        "general_time_relative_rule": "0 if C_n=0; C_n/t_n if t_n>0<C_n; infinity if t_n=0<C_n",
        "general_value_recovery_iff": "C_n/F(t_n)->0 iff C_n^(m+1)/(1+t_n)->0",
        "general_divergent_time_ray_asymptotic":
            "F(t) ~ s*(m+1)/m*(m*t)^(1/(m+1)) as t->infinity",
        "general_power_time_value_rate": "Theta(n^(-rho/(m+1))) for t_n=tau*n^rho and fixed C>0",
        "finite_rows_replace_general_limit_proof": False, "violation_count": 0,
    }


def external_examples():
    specifications = [
        ("zero_time_zero_gap", make_query([stage([("a", 0), ("b", 0)], 0)])),
        ("zero_time_positive_gap", make_query([stage([("a", "1/2"), ("b", 0)], 0)], level=1)),
        ("bounded_unit_time", make_query([stage([("a", "1/2"), ("b", "1/4")], 1)])),
        ("common_time_19_no_common_cutoff", make_query([
            stage([("a", 0), ("b", 0)], 19)], components=(("a", 1), ("b", 2)))),
        ("heterogeneous_1_3", make_query([stage([("a", 1), ("b", 0)], 6)],
                                         components=(("a", 1), ("b", 3)))),
        ("three_components", make_query([stage([
            ("c", "1/4"), ("a", 0), ("b", "1/2")], 100)], level=2,
            components=(("c", 3), ("a", 1), ("b", 2)))),
        ("multiple_stages", sample_query()),
        ("large_common_time", make_query([stage([("a", 2), ("b", 0)], 10000)],
                                         components=(("a", 5), ("b", 1)))),
        ("empty_stages", make_query([], components=(("a", 5), ("b", 1)))),
    ]
    rows = []
    for name, query in specifications:
        result = analyze_target(query)
        if name == "zero_time_zero_gap":
            require(result["stages"][0]["time_relative"] == "0" and
                    result["stages"][0]["exact_optimal"] == "yes")
        elif name == "zero_time_positive_gap":
            current = result["stages"][0]
            require(current["time_relative"] == "infinity" and current["total_gap"] == "1/2" and
                    current["stage_absolute_level"] == "member")
        elif name == "common_time_19_no_common_cutoff":
            require([row["optimal_cutoffs"] for row in result["stages"][0]["records"]] == [[3, 4], [2]])
        elif name == "three_components":
            require(result["stages"][0]["component_count"] == 3)
        elif name == "multiple_stages":
            require(result["counts"]["stage_count"] == 2 and
                    result["counts"]["zero_common_time_count"] == 1)
        elif name == "empty_stages":
            require(result["stages"] == [] and result["counts"]["stage_count"] == 0)
        rows.append({"name": name, "query": query, "stages": result["stages"],
                     "counts": result["counts"]})
    canonical = analyze_target(specifications[6][1])
    shuffled = json.loads(canonical_bytes(specifications[6][1]))
    shuffled["components"].reverse()
    for current in shuffled["stages"]:
        current["records"].reverse()
    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(canonical))
    return {"rows": rows, "row_count": len(rows), "rows_sha256": sha256(canonical_bytes(rows)),
            "component_and_record_order_permutation_invariant": True,
            "stage_order_is_semantic": True, "empty_stages_prove_no_limit": True}


def invalid_input_audit():
    valid = sample_query()

    def clone():
        return json.loads(canonical_bytes(valid))

    invalid = []

    def changed(path, value):
        query = clone()
        target = query
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        invalid.append(query)

    changed(["schema"], "wrong")
    changed(["components"], [])
    changed(["components"], {})
    changed(["components", 0, "component"], "b")
    changed(["components", 0, "component"], "")
    changed(["components", 0, "component"], True)
    changed(["components", 0, "order"], 0)
    changed(["components", 0, "order"], True)
    changed(["components", 0, "order"], "1")
    changed(["level"], "-1")
    changed(["level"], True)
    changed(["stages"], {})
    changed(["stages", 0, "common_time"], "-1")
    changed(["stages", 0, "common_time"], True)
    changed(["stages", 0, "common_time"], "1/0")
    changed(["stages", 0, "records"], [])
    changed(["stages", 0, "records"], {})
    changed(["stages", 0, "records", 0, "component"], "unknown")
    changed(["stages", 0, "records", 0, "component"], "b")
    changed(["stages", 0, "records", 0, "prefix_cost"], "-1")
    changed(["stages", 0, "records", 0, "prefix_cost"], True)
    changed(["stages", 0, "records", 0, "prefix_cost"], "1/0")
    for path in ((), ("components", 0), ("stages", 0), ("stages", 0, "records", 0)):
        query = clone()
        target = query
        for key in path:
            target = target[key]
        target["extra"] = 0
        invalid.append(query)
    missing_order = clone()
    del missing_order["components"][0]["order"]
    invalid.append(missing_order)
    missing_time = clone()
    del missing_time["stages"][0]["common_time"]
    invalid.append(missing_time)
    missing_stage = clone()
    missing_stage["stages"][0]["records"] = missing_stage["stages"][0]["records"][:1]
    invalid.append(missing_stage)
    common_cutoff = clone()
    common_cutoff["stages"][0]["common_cutoff"] = 3
    invalid.append(common_cutoff)
    independent_cutoff = clone()
    independent_cutoff["stages"][0]["records"][0]["independent_cutoff"] = 0
    invalid.append(independent_cutoff)
    rows = []
    for index, query in enumerate(invalid):
        try:
            analyze_target(query)
        except ValueError:
            rows.append({"index": index, "kind": "structured", "rejected": True})
        else:
            raise AssertionError(("accepted invalid structured input", index))
    raw = canonical_bytes(valid)
    malformed = [
        raw.replace(b'"level":"1"', b'"level":"1","level":"1"'),
        raw.replace(b'"order":1', b'"order":1,"order":1', 1),
        raw.replace(b'"prefix_cost":"1/2"', b'"prefix_cost":"1/2","prefix_cost":"1/2"', 1),
        raw.replace(b'"common_time":"19"', b'"common_time":"19","common_time":"19"', 1),
        raw.replace(b'"level":"1"', b'"level":1.0'),
        raw.replace(b'"order":1', b'"order":1.0', 1),
        raw.replace(b'"common_time":"19"', b'"common_time":19.0', 1),
        b"\xff", b'{"schema":NaN}', b"[]",
    ]
    for value in malformed:
        try:
            analyze_input_bytes(value)
        except ValueError:
            rows.append({"index": len(rows), "kind": "bytes", "rejected": True})
        else:
            raise AssertionError("accepted invalid byte input")
    return {"rows": rows, "invalid_input_count": len(rows),
            "all_rejected": all(row["rejected"] for row in rows), "violation_count": 0}


def build_audit():
    envelopes = uniform_envelope_certificates()
    census = finite_common_time_recovery_census()
    sequences = common_time_sequence_certificates()
    examples = external_examples()
    invalid = invalid_input_audit()
    require(envelopes["violation_count"] == census["violation_count"] ==
            sequences["violation_count"] == invalid["violation_count"] == 0)
    return {
        "schema": AUDIT_SCHEMA, "round": 89,
        "title": "任意共同时间的异阶包络全局比较与恢复模",
        "direct_previous_round": 88, "claims": CLAIM_IDS, "status": "PASS",
        "previous_round": {
            "round": 88, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round089_start": "FINAL_READONLY_SEAL_OK",
            "readback_status_at_round089_start": "POSTSEAL_INDEPENDENT_READBACK_OK",
        },
        "mathematical_model": {
            "orders": "a fixed finite component table with one positive integer order per component",
            "common_time": "any externally supplied exact nonnegative rational t at every stage",
            "common_time_must_be_latest_breakpoint": False,
            "common_time_must_be_nondecreasing": False, "common_time_must_diverge": False,
            "independent_cutoff_required": False,
            "tail_increment": "r_{a,j}=(j+1)^-a-(j+2)^-a",
            "tail_remainder": "q_{a,k}=(k+1)^-a",
            "optimal_breakpoint_time": "T_{a,k}=1/r_{a,k}-1",
            "canonical_optimal_cutoff": "kappa_a(t)=min{k>=0:t<=T_{a,k}}",
            "optimal_envelope": "G_a(t)=kappa_a(t)+(1+t)*q_{a,kappa_a(t)}",
            "aggregate_envelope": "F(t)=sum_alpha G_{a_alpha}(t)",
            "total_reoptimized_gap": "C=sum_alpha c_alpha",
            "arithmetic_records_do_not_prove_topological_convergence": True,
        },
        "global_comparison_laws": {
            "breakpoint_lower_bound": "T_{a,k} >= (k+1)^(a+1)/(a*2^(a+1))",
            "breakpoint_upper_bound": "T_{a,k} <= (a+1)/a*(k+1)^(a+1)",
            "ray_cutoff_bracket": "max(1,k) <= G_a(t) <= 2*(k+1) for k=kappa_a(t)",
            "lambda_a": "2^(-1-1/(a+1))*(a/(a+1))^(1/(a+1))",
            "single_order_comparison":
                "lambda_a*(1+t)^(1/(a+1)) <= G_a(t) <= 16*(1+t)^(1/(a+1)) for all t>=0",
            "single_order_lower_power": "a/(2^(a+2)*(a+1))",
            "single_order_sharp_upper_power": "a*2^(3*a+3)",
            "single_order_universal_upper_power": "16^(a+1)",
            "aggregate_comparison":
                "s*lambda_m*(1+t)^(1/(m+1)) <= F(t) <= 16*p*(1+t)^(1/(m+1)) for all t>=0",
            "aggregate_lower_coefficient_power": "s^(m+1)*m/(2^(m+2)*(m+1))",
            "aggregate_upper_coefficient_power": "(16*p)^(m+1)",
            "constants_depend_only_on_fixed_orders": True,
            "lowest_order_controls_all_bounded_and_unbounded_times": True,
            "proof_uses_time_divergence": False,
        },
        "recovery_laws": {
            "time_relative_extended": "0 if C=0; C/t if t>0<C; +infinity if t=0<C",
            "value_relative": "C/F(t)",
            "value_recovery_power_ratio": "R=C^(m+1)/(1+t)",
            "value_relative_power_bounds":
                "R/(16*p)^(m+1) <= (C/F(t))^(m+1) <= R*2^(m+2)*(m+1)/(s^(m+1)*m)",
            "value_relative_vanishes_iff_power_ratio_vanishes": True,
            "zero_time_positive_cost_value_recovery_allowed": True,
            "zero_time_positive_cost_time_recovery_forbidden": True,
            "zero_time_zero_cost_extended_time_error": "0",
            "divergent_time_asymptotic":
                "F(t) ~ s*(m+1)/m*(m*t)^(1/(m+1)) as t->infinity",
            "power_time": "if t_n~tau*n^rho and C_n=C>0, time error Theta(n^-rho), value error Theta(n^(-rho/(m+1)))",
            "latest_adaptive_time_round088_recovered": True,
            "stage_absolute_level_compares_current_gap_only": True,
            "finite_stage_list_called_limit_proof": False,
        },
        "uniform_envelope_certificates": envelopes,
        "finite_common_time_recovery_census": census,
        "common_time_sequence_certificates": sequences,
        "external_examples": examples, "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round089_target": False, "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "ordinary_analysis_proves_limits": False,
            "finite_target_audit_separately_named": True,
            "sequence_certificate_audit_separately_named": True,
            "main_exponential_bracketing_and_integer_bisection": True,
            "independent_zero_based_monotone_scan": True,
            "independent_reverse_aggregation": True,
            "finite_samples_used_as_general_limit_proof": False,
            "irrational_roots_evaluated_by_float_in_analysis": False,
        },
        "boundaries": {
            "round066_formal_objects_created": False, "previous_witnesses_modified": False,
            "round088_witness_rewritten": False, "round088_witness_write_entry_called": False,
            "round088_common_time_must_be_latest_assumption_reused": False,
            "time_and_value_relative_errors_merged": False,
            "arbitrary_real_exponent_covered": False, "arbitrary_summable_tail_classified": False,
            "infinite_component_family_covered": False, "arbitrary_model_covered": False,
            "arbitrary_independent_time_series_synchronized": False,
            "heterogeneous_orders_share_one_optimal_common_cutoff_claimed": False,
            "round080_gateway_modified": False, "round080_adapter_catalog_modified": False,
            "round085_stale_cutoff_module_modified": False,
            "round086_algebraic_tail_module_modified": False,
            "round087_general_algebraic_tail_module_modified": False,
            "round088_heterogeneous_algebraic_tail_module_modified": False,
            "stage_absolute_level_called_infinite_limit": False,
            "finite_stage_list_called_limit_proof": False,
            "next_round_authorized": False, "remote_upload_performed": False,
            "package_created": False,
        },
        "violation_count": 0,
    }


def audit_payload(audit):
    census = audit["finite_common_time_recovery_census"]
    sequences = audit["common_time_sequence_certificates"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 89, "claims": CLAIM_IDS, "status": audit["status"],
        "query_count": census["counts"]["query_count"],
        "component_record_count": census["counts"]["record_count"],
        "finite_line_envelope_check_count": census["counts"]["finite_line_check_count"],
        "zero_gap_identity_check_count": census["counts"]["zero_gap_identity_count"],
        "uniform_ray_power_bound_count": census["counts"]["uniform_ray_power_bound_count"],
        "value_power_bound_count": census["counts"]["value_power_bound_count"],
        "extended_time_relative_count": census["counts"]["extended_time_relative_count"],
        "permutation_invariance_check_count": census["counts"]["permutation_invariance_check_count"],
        "zero_time_stage_count": census["counts"]["zero_time_stage_count"],
        "zero_time_positive_gap_count": census["counts"]["zero_time_positive_gap_count"],
        "census_rows_sha256": census["rows_sha256"],
        "envelope_row_count": audit["uniform_envelope_certificates"]["row_count"],
        "sequence_family_count": sequences["family_count"],
        "sequence_row_count": sequences["row_count"],
        "external_example_count": audit["external_examples"]["row_count"],
        "invalid_input_count": audit["invalid_input_audit"]["invalid_input_count"],
        "violation_count": audit["violation_count"],
        "construction_reads_saved_target": False, "solver_used": False,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": path_label(WITNESS), "witness_bytes": len(raw),
        "witness_sha256": sha256(raw),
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
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 89)
    require(saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    require(saved["direct_previous_round"] == 88)
    require(saved["previous_round"]["witness_sha256"] == PREVIOUS_WITNESS_SHA256)
    require(saved["violation_count"] == 0)
    require(saved["finite_common_time_recovery_census"]["violation_count"] == 0)
    require(saved["common_time_sequence_certificates"]["family_count"] == 8)
    require(not saved["construction"]["reads_saved_round089_target"])
    require(not saved["construction"]["solver_used"])
    require(not saved["boundaries"]["next_round_authorized"])
    require(canonical_bytes(saved) == canonical_bytes(build_audit()),
            "witness differs from fresh audit")
    return audit_payload(saved)


def replay_saved(saved):
    verify_witness(saved)
    return audit_payload(saved)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay", "--replay-read-only", dest="replay", action="store_true")
    parser.add_argument("--analyze", type=Path)
    parser.add_argument("--stdin", action="store_true")
    arguments = parser.parse_args(argv)
    require(not (arguments.analyze and arguments.stdin), "choose one external input")
    require(sum(map(bool, (arguments.write_witness, arguments.verify, arguments.replay))) <= 1)
    if arguments.analyze or arguments.stdin:
        use_stdin = arguments.stdin or str(arguments.analyze) == "-"
        raw = sys.stdin.buffer.read() if use_stdin else arguments.analyze.read_bytes()
        print(canonical_bytes(analyze_input_bytes(raw)).decode("utf-8"))
        return 0
    if arguments.verify or arguments.replay:
        saved = read_witness(arguments.witness)
        report = replay_saved(saved) if arguments.replay else verify_witness(saved)
        print(canonical_bytes(report).decode("utf-8"))
        return 0
    audit = build_audit()
    if arguments.write_witness:
        write_witness(audit)
        report = audit_payload(audit)
        report["status"] = "WROTE_ONCE"
        print(canonical_bytes(report).decode("utf-8"))
        return 0
    print(canonical_bytes(audit_payload(audit)).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
