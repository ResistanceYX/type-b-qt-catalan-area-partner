"""Branch 01, round 088: heterogeneous algebraic tails reoptimized at a common time."""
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
WITNESS = ROOT / "见证/运输/branch01-heterogeneous-algebraic-tail.json"
INPUT_SCHEMA = "typeb.branch01.heterogeneous-algebraic-tail-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.heterogeneous-algebraic-tail.result.v1"
AUDIT_SCHEMA = "typeb.branch01.heterogeneous-algebraic-tail.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T216", "B01-T217"]
PREVIOUS_WITNESS_SHA256 = "ba3827278aa3ff4f5383f5ed890026e2b7c27e47b18d7029e0570e3bf89de62f"
ORDERS = (1, 2, 3, 5)
ORDER_PAIRS = ((1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3))
LEVELS = (Fraction(0), Fraction(1))
COSTS = (Fraction(0), Fraction(1, 2))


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


def cutoff_value(value, field):
    require(type(value) is int and value >= 0, field)
    return value


def order_value(value):
    require(type(value) is int and value >= 1, "order must be a positive integer")
    return value


def tail_remainder(order, cutoff):
    order_value(order)
    cutoff_value(cutoff, "cutoff")
    return Fraction(1, (cutoff + 1) ** order)


def tail_increment(order, index):
    cutoff_value(index, "index")
    return tail_remainder(order, index) - tail_remainder(order, index + 1)


def tail_time(order, cutoff):
    """T_{a,k}=1/r_{a,k}-1, evaluated directly from the tail increment."""
    order_value(order)
    cutoff_value(cutoff, "cutoff")
    return 1 / tail_increment(order, cutoff) - 1


def affine_line(order, cutoff, time):
    require(type(time) is Fraction and time >= 0)
    return cutoff + (1 + time) * tail_remainder(order, cutoff)


def algebraic_ray(order, cutoff):
    return affine_line(order, cutoff, tail_time(order, cutoff))


def optimal_cutoff(order, time):
    """Least k with t<=T_{a,k}: exponential bracketing followed by integer bisection."""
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


def optimal_cutoffs(order, time):
    cutoff = optimal_cutoff(order, time)
    if time == tail_time(order, cutoff):
        return [cutoff, cutoff + 1]
    return [cutoff]


def envelope(order, time):
    cutoff = optimal_cutoff(order, time)
    return affine_line(order, cutoff, time)


def adaptive_cutoff(length, cost):
    require(type(length) is int and length >= 1 and cost >= 0)
    return length + math.ceil(length * cost)


def adaptive_time_bound(order, length):
    order_value(order)
    require(type(length) is int and length >= 1)
    return Fraction(order * 2 ** (order + 1), length ** (order + 1))


def normalize_query(query):
    fields = {"schema", "components", "level", "stages"}
    require(type(query) is dict and set(query) == fields, "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = []
    identifiers = []
    orders = {}
    for raw in query["components"]:
        require(type(raw) is dict and set(raw) == {"component", "order"},
                "component fields")
        identifier = raw["component"]
        require(type(identifier) is str and bool(identifier), "component id")
        order = order_value(raw["order"])
        identifiers.append(identifier)
        orders[identifier] = order
        components.append({"component": identifier, "order": order})
    require(len(set(identifiers)) == len(identifiers), "component ids must be unique")
    components.sort(key=lambda row: row["component"])
    level = exact_rational(query["level"], "level")
    require(level >= 0, "level must be nonnegative")
    expected = set(identifiers)
    require(type(query["stages"]) is list, "stages must be a list")
    stages = []
    for raw_stage in query["stages"]:
        require(type(raw_stage) is dict and set(raw_stage) == {"records"},
                "stage fields")
        require(type(raw_stage["records"]) is list, "records must be a list")
        records = []
        seen = []
        for raw in raw_stage["records"]:
            require(type(raw) is dict and set(raw) ==
                    {"component", "prefix_cost", "independent_cutoff"}, "record fields")
            identifier = raw["component"]
            require(type(identifier) is str and identifier in expected,
                    "record component reference")
            seen.append(identifier)
            cost = exact_rational(raw["prefix_cost"], "prefix cost")
            require(cost >= 0, "prefix cost must be nonnegative")
            independent = cutoff_value(raw["independent_cutoff"], "independent cutoff")
            records.append({"component": identifier, "prefix_cost": str(cost),
                            "independent_cutoff": independent})
        require(len(seen) == len(components) and set(seen) == expected,
                "each stage must contain every component exactly once")
        records.sort(key=lambda row: row["component"])
        stages.append({"records": records})
    return {"schema": INPUT_SCHEMA, "components": components,
            "level": str(level), "stages": stages}


def record_values(order, record, common_time):
    """Evaluate the old affine candidate and the newly optimized envelope directly."""
    cost = Fraction(record["prefix_cost"])
    independent = record["independent_cutoff"]
    own_time = tail_time(order, independent)
    own_ray = algebraic_ray(order, independent)
    cutoff = optimal_cutoff(order, common_time)
    minimizers = optimal_cutoffs(order, common_time)
    ray = affine_line(order, cutoff, common_time)
    old_affine = affine_line(order, independent, common_time)
    new_affine = affine_line(order, cutoff, common_time)
    old_extra = old_affine - ray
    old_gap = cost + old_extra
    new_gap = cost + new_affine - ray
    own_gap = cost + independent + own_time * tail_remainder(order, independent) + \
        tail_remainder(order, independent) - own_ray
    require(own_gap == cost)
    require(old_extra >= 0 and (old_extra == 0) == (independent in minimizers))
    require(new_affine == ray and new_gap == cost)
    require(cutoff in minimizers and common_time >= own_time)
    return {
        "component": record["component"], "order": order,
        "prefix_cost": str(cost), "independent_cutoff": independent,
        "own_time": str(own_time), "own_optimal_ray": str(own_ray),
        "own_gap": str(cost), "own_time_relative": str(cost / own_time),
        "own_value_relative": str(cost / own_ray),
        "reoptimized_cutoff": cutoff, "optimal_cutoffs": minimizers,
        "old_affine_value": str(old_affine), "reoptimized_affine_value": str(new_affine),
        "common_optimal_ray_per_component": str(ray),
        "old_extra_gap": str(old_extra), "old_gap": str(old_gap),
        "reoptimized_extra_gap": "0", "reoptimized_gap": str(new_gap),
        "old_candidate_optimal": old_extra == 0,
    }


def analyze_stage(orders, stage_value, level, index):
    own_times = {row["component"]: tail_time(orders[row["component"]],
                                              row["independent_cutoff"])
                 for row in stage_value["records"]}
    common_time = max(own_times.values())
    latest = sorted(key for key, value in own_times.items() if value == common_time)
    records = [record_values(orders[row["component"]], row, common_time)
               for row in stage_value["records"]]
    for row in records:
        row["latest_independent_breakpoint"] = row["component"] in latest
    prefix = sum((Fraction(row["prefix_cost"]) for row in records), Fraction(0))
    old_extra = sum((Fraction(row["old_extra_gap"]) for row in records), Fraction(0))
    old_gap = sum((Fraction(row["old_gap"]) for row in records), Fraction(0))
    gap = sum((Fraction(row["reoptimized_gap"]) for row in records), Fraction(0))
    ray = sum((Fraction(row["common_optimal_ray_per_component"])
               for row in records), Fraction(0))
    require(old_gap == prefix + old_extra and gap == prefix)
    exact = gap == 0
    return {
        "stage": index, "common_time": str(common_time),
        "latest_components": latest, "component_count": len(records), "records": records,
        "total_prefix_cost": str(prefix), "total_old_extra_gap": str(old_extra),
        "total_old_gap": str(old_gap), "total_gap": str(gap),
        "composite_optimal_ray": str(ray), "time_relative": str(gap / common_time),
        "value_relative": str(gap / ray),
        "stage_absolute_level": "member" if gap <= level else "nonmember",
        "exact_optimal": "yes" if exact else "no",
        "all_old_candidates_optimal": old_extra == 0,
        "finite_stage_limit_claimed": False,
    }


def analyze_target(query):
    normalized = normalize_query(query)
    orders = {row["component"]: row["order"] for row in normalized["components"]}
    level = Fraction(normalized["level"])
    stages = [analyze_stage(orders, stage_value, level, index)
              for index, stage_value in enumerate(normalized["stages"], 1)]
    counts = {
        "stage_count": len(stages),
        "component_record_count": sum(value["component_count"] for value in stages),
        "absolute_member": sum(value["stage_absolute_level"] == "member" for value in stages),
        "absolute_nonmember": sum(value["stage_absolute_level"] == "nonmember" for value in stages),
        "exact_yes": sum(value["exact_optimal"] == "yes" for value in stages),
        "exact_no": sum(value["exact_optimal"] == "no" for value in stages),
        "all_old_optimal_stage_count": sum(value["all_old_candidates_optimal"] for value in stages),
        "old_extra_positive_stage_count": sum(not value["all_old_candidates_optimal"]
                                               for value in stages),
    }
    return {
        "schema": OUTPUT_SCHEMA, "input": normalized,
        "semantics": "heterogeneous marked-edge algebraic tails reoptimized at the latest independent breakpoint",
        "stages": stages, "counts": counts,
        "ordinary_analysis_proves_asymptotic_recovery": False,
        "topological_convergence_inferred_from_arithmetic_records": False,
        "construction_reads_saved_target": False, "solver_used": False,
    }


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def stage(rows):
    return {"records": [{"component": identifier, "prefix_cost": str(cost),
                         "independent_cutoff": independent}
                        for identifier, cost, independent in rows]}


def make_query(stages=None, level=0, components=(("a", 1), ("b", 2))):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": identifier, "order": order_value(order)}
                           for identifier, order in components],
            "level": str(level), "stages": list(stages or [])}


def sample_query():
    return make_query([
        stage([("b", 0, 2), ("a", "1/2", 3)]),
        stage([("a", 0, 1), ("b", "1/4", 4)]),
    ], level=1)


def common_cutoff_counterexample():
    time = Fraction(19)
    first = optimal_cutoffs(1, time)
    second = optimal_cutoffs(2, time)
    require(first == [3, 4] and second == [2])
    require(tail_time(1, 3) == time)
    require(tail_time(2, 1) == Fraction(31, 5) < time < tail_time(2, 2) == Fraction(137, 7))
    require(not set(first).intersection(second))
    return {
        "common_time": str(time), "order1_optimal_cutoffs": first,
        "order2_optimal_cutoffs": second,
        "order1_optimal_ray": str(envelope(1, time)),
        "order2_optimal_ray": str(envelope(2, time)),
        "order2_lower_breakpoint": str(tail_time(2, 1)),
        "order2_upper_breakpoint": str(tail_time(2, 2)),
        "single_common_optimal_cutoff_exists": False,
        "common_time_implies_common_cutoff": False,
    }


def envelope_certificates():
    rows = []
    check_count = 0
    for order in ORDERS:
        for cutoff in range(5):
            time = tail_time(order, cutoff)
            ray = envelope(order, time)
            require(optimal_cutoff(order, time) == cutoff)
            require(optimal_cutoffs(order, time) == [cutoff, cutoff + 1])
            require(ray == algebraic_ray(order, cutoff) ==
                    affine_line(order, cutoff + 1, time))
            finite_values = [affine_line(order, candidate, time)
                             for candidate in range(cutoff + 4)]
            require(all(value >= ray for value in finite_values))
            require([i for i, value in enumerate(finite_values) if value == ray] ==
                    [cutoff, cutoff + 1])
            rows.append({"order": order, "kind": "breakpoint", "cutoff": cutoff,
                         "time": str(time), "optimal_cutoffs": [cutoff, cutoff + 1],
                         "ray": str(ray), "finite_candidate_range": [0, cutoff + 3],
                         "finite_row_is_global_proof": False})
            check_count += cutoff + 7
        for cutoff in range(1, 5):
            lower = tail_time(order, cutoff - 1)
            upper = tail_time(order, cutoff)
            time = (lower + upper) / 2
            ray = envelope(order, time)
            require(optimal_cutoffs(order, time) == [cutoff])
            finite_values = [affine_line(order, candidate, time)
                             for candidate in range(cutoff + 4)]
            require(all(value >= ray for value in finite_values))
            require([i for i, value in enumerate(finite_values) if value == ray] == [cutoff])
            rows.append({"order": order, "kind": "open_interval", "cutoff": cutoff,
                         "time": str(time), "optimal_cutoffs": [cutoff], "ray": str(ray),
                         "finite_candidate_range": [0, cutoff + 3],
                         "finite_row_is_global_proof": False})
            check_count += cutoff + 6
        zero_ray = envelope(order, Fraction(0))
        require(zero_ray == 1 and optimal_cutoffs(order, Fraction(0)) == [0])
        require(all(affine_line(order, candidate, Fraction(0)) >= 1
                    for candidate in range(5)))
        rows.append({"order": order, "kind": "zero_time", "cutoff": 0, "time": "0",
                     "optimal_cutoffs": [0], "ray": "1", "finite_candidate_range": [0, 4],
                     "finite_row_is_global_proof": False})
        check_count += 7
        differences = [1 - (1 + Fraction(19)) *
                       (tail_remainder(order, k) - tail_remainder(order, k + 1))
                       for k in range(5)]
        require(all(left < right for left, right in zip(differences, differences[1:])))
    return {"rows": rows, "row_count": len(rows), "check_count": check_count,
            "orders": list(ORDERS), "finite_checks_replace_global_proof": False,
            "violation_count": 0}


def finite_heterogeneous_reoptimization_census():
    """Named finite target audit; it does not manufacture or replace general proofs."""
    keys = (
        "query_count", "stage_count", "component_record_count", "own_gap_identity_check_count",
        "old_gap_identity_check_count", "old_extra_nonnegative_check_count",
        "old_extra_zero_iff_optimal_check_count", "reoptimized_extra_zero_check_count",
        "reoptimized_gap_identity_check_count", "optimal_cutoff_check_count",
        "optimal_set_check_count", "finite_line_envelope_check_count",
        "common_time_latest_check_count", "composite_old_gap_check_count",
        "composite_gap_check_count", "ratio_check_count", "absolute_answer_check_count",
        "exact_answer_check_count", "permutation_invariance_check_count",
        "absolute_member", "absolute_nonmember", "exact_yes", "exact_no",
        "all_old_optimal_stage_count", "old_extra_positive_stage_count",
    )
    counts = dict.fromkeys(keys, 0)
    rows = []
    for left_order, right_order in ORDER_PAIRS:
        orders = (("a", left_order), ("b", right_order))
        for left_k, right_k in itertools.product(range(3), repeat=2):
            for left_cost, right_cost in itertools.product(COSTS, repeat=2):
                base = make_query([stage([("a", left_cost, left_k),
                                          ("b", right_cost, right_k)])], components=orders)
                for level in LEVELS:
                    query = dict(base, level=str(level))
                    result = analyze_target(query)
                    current = result["stages"][0]
                    common_time = Fraction(current["common_time"])
                    counts["query_count"] += 1
                    counts["stage_count"] += 1
                    counts["component_record_count"] += 2
                    counts["absolute_" + current["stage_absolute_level"]] += 1
                    counts["exact_" + current["exact_optimal"]] += 1
                    counts["all_old_optimal_stage_count"] += int(current["all_old_candidates_optimal"])
                    counts["old_extra_positive_stage_count"] += int(not current["all_old_candidates_optimal"])
                    old_gaps = []
                    new_gaps = []
                    extras = []
                    for row in current["records"]:
                        order = row["order"]
                        independent = row["independent_cutoff"]
                        cost = Fraction(row["prefix_cost"])
                        own_time = tail_time(order, independent)
                        own_ray = algebraic_ray(order, independent)
                        own_direct = cost + independent + (1 + own_time) * \
                            tail_remainder(order, independent) - own_ray
                        require(own_direct == cost == Fraction(row["own_gap"]))
                        counts["own_gap_identity_check_count"] += 1
                        cutoff = row["reoptimized_cutoff"]
                        minimizers = row["optimal_cutoffs"]
                        require(cutoff == optimal_cutoff(order, common_time))
                        require(minimizers == optimal_cutoffs(order, common_time))
                        counts["optimal_cutoff_check_count"] += 1
                        counts["optimal_set_check_count"] += 1
                        ray = envelope(order, common_time)
                        old_direct = cost + affine_line(order, independent, common_time) - ray
                        require(old_direct == Fraction(row["old_gap"]))
                        counts["old_gap_identity_check_count"] += 1
                        extra = Fraction(row["old_extra_gap"])
                        require(extra >= 0)
                        require((extra == 0) == (independent in minimizers))
                        counts["old_extra_nonnegative_check_count"] += 1
                        counts["old_extra_zero_iff_optimal_check_count"] += 1
                        require(Fraction(row["reoptimized_extra_gap"]) == 0)
                        require(Fraction(row["reoptimized_gap"]) == cost)
                        counts["reoptimized_extra_zero_check_count"] += 1
                        counts["reoptimized_gap_identity_check_count"] += 1
                        upper = max(5, cutoff + 4, independent + 2)
                        finite_values = [affine_line(order, candidate, common_time)
                                         for candidate in range(upper)]
                        require(all(value >= ray for value in finite_values))
                        require([i for i, value in enumerate(finite_values) if value == ray] ==
                                minimizers)
                        counts["finite_line_envelope_check_count"] += upper
                        require(common_time == max(tail_time(left_order, left_k),
                                                   tail_time(right_order, right_k)))
                        require(current["latest_components"] == sorted(
                            identifier for identifier, order_value_, k in
                            (("a", left_order, left_k), ("b", right_order, right_k))
                            if tail_time(order_value_, k) == common_time))
                        counts["common_time_latest_check_count"] += 1
                        old_gaps.append(old_direct)
                        new_gaps.append(cost)
                        extras.append(extra)
                    require(sum(old_gaps, Fraction(0)) == Fraction(current["total_old_gap"]) ==
                            sum(extras, Fraction(0)) + sum(new_gaps, Fraction(0)))
                    counts["composite_old_gap_check_count"] += 1
                    require(sum(new_gaps, Fraction(0)) == Fraction(current["total_gap"]) ==
                            Fraction(current["total_prefix_cost"]))
                    counts["composite_gap_check_count"] += 1
                    require(Fraction(current["time_relative"]) == sum(new_gaps, Fraction(0)) / common_time)
                    require(Fraction(current["value_relative"]) == sum(new_gaps, Fraction(0)) /
                            Fraction(current["composite_optimal_ray"]))
                    counts["ratio_check_count"] += 2
                    expected_absolute = "member" if sum(new_gaps, Fraction(0)) <= level else "nonmember"
                    require(current["stage_absolute_level"] == expected_absolute)
                    counts["absolute_answer_check_count"] += 1
                    require(current["exact_optimal"] == ("yes" if sum(new_gaps, Fraction(0)) == 0 else "no"))
                    counts["exact_answer_check_count"] += 1
                    shuffled = json.loads(canonical_bytes(query))
                    shuffled["components"].reverse()
                    shuffled["stages"][0]["records"].reverse()
                    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(result))
                    counts["permutation_invariance_check_count"] += 1
                    rows.append({
                        "orders": [left_order, right_order], "independent_cutoffs": [left_k, right_k],
                        "prefix_costs": [str(left_cost), str(right_cost)], "level": str(level),
                        "common_time": current["common_time"],
                        "reoptimized_cutoffs": [row["reoptimized_cutoff"] for row in current["records"]],
                        "optimal_cutoffs": [row["optimal_cutoffs"] for row in current["records"]],
                        "total_old_extra_gap": current["total_old_extra_gap"],
                        "total_old_gap": current["total_old_gap"], "total_gap": current["total_gap"],
                        "stage_absolute_level": current["stage_absolute_level"],
                        "exact_optimal": current["exact_optimal"],
                    })
    return {"counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "order_pairs": [list(pair) for pair in ORDER_PAIRS],
            "ordinary_analysis_enumerates_sequences_or_limits": False,
            "finite_grid_replaces_general_proof": False, "violation_count": 0}


def adaptive_family_query(specification, length):
    components = [(row["component"], row["order"]) for row in specification["components"]]
    records = []
    for row in specification["components"]:
        cost = Fraction(row["cost"])
        records.append((row["component"], cost, adaptive_cutoff(length, cost)))
    return make_query([stage(records)], components=components)


def adaptive_transport_certificates():
    specifications = [
        {"name": "orders_1_3_costs_1_0", "components": [
            {"component": "linear", "order": 1, "cost": "1"},
            {"component": "cubic", "order": 3, "cost": "0"}],
         "lengths": [1, 2, 3, 4, 6, 8, 12, 16]},
        {"name": "orders_2_5_costs_half_quarter", "components": [
            {"component": "square", "order": 2, "cost": "1/2"},
            {"component": "fifth", "order": 5, "cost": "1/4"}],
         "lengths": [1, 2, 3, 4, 6, 8]},
        {"name": "same_order_2_costs_1_half", "components": [
            {"component": "left", "order": 2, "cost": "1"},
            {"component": "right", "order": 2, "cost": "1/2"}],
         "lengths": [1, 2, 3, 4, 6, 8]},
        {"name": "three_orders_1_2_3", "components": [
            {"component": "one", "order": 1, "cost": "1/3"},
            {"component": "two", "order": 2, "cost": "0"},
            {"component": "three", "order": 3, "cost": "1/2"}],
         "lengths": [1, 2, 3, 4, 6, 8]},
    ]
    families = []
    check_count = 0
    for specification in specifications:
        rows = []
        costs = [Fraction(row["cost"]) for row in specification["components"]]
        orders = [row["order"] for row in specification["components"]]
        total_cost = sum(costs, Fraction(0))
        require(total_cost > 0)
        for length in specification["lengths"]:
            query = adaptive_family_query(specification, length)
            result = analyze_target(query)
            current = result["stages"][0]
            time = Fraction(current["common_time"])
            ray = Fraction(current["composite_optimal_ray"])
            gap = Fraction(current["total_gap"])
            require(gap == total_cost)
            by_component = {row["component"]: row for row in current["records"]}
            for component, cost, order in zip(specification["components"], costs, orders):
                row = by_component[component["component"]]
                independent = adaptive_cutoff(length, cost)
                require(row["independent_cutoff"] == independent)
                require(cost / tail_time(order, independent) <= adaptive_time_bound(order, length))
                require(cost / algebraic_ray(order, independent) <= Fraction(1, length))
                check_count += 4
            time_bound = sum((adaptive_time_bound(order, length) for order in orders), Fraction(0))
            value_bound = Fraction(len(orders), length)
            require(gap / time <= time_bound and gap / ray <= value_bound)
            check_count += 3
            rows.append({"n": length, "common_time": current["common_time"],
                         "composite_optimal_ray": current["composite_optimal_ray"],
                         "total_gap": current["total_gap"], "time_relative": current["time_relative"],
                         "value_relative": current["value_relative"],
                         "time_transport_bound": str(time_bound),
                         "value_transport_bound": str(value_bound),
                         "time_bound_slack": str(time_bound - gap / time),
                         "value_bound_slack": str(value_bound - gap / ray),
                         "finite_row_is_limit_proof": False})
        families.append({"name": specification["name"], "components": specification["components"],
                         "total_fixed_prefix_cost": str(total_cost), "rows": rows,
                         "time_transport_limit": "0", "value_transport_limit": "0"})
    return {"families": families, "family_count": len(families),
            "row_count": sum(len(row["rows"]) for row in families), "check_count": check_count,
            "latest_common_time_reoptimized_time_transport_automatic": True,
            "latest_common_time_reoptimized_value_transport_automatic": True,
            "extra_cross_component_stale_condition_required": False,
            "finite_rows_replace_general_limit_proof": False, "violation_count": 0}


def heterogeneous_rate_spectrum_certificates():
    """General asymptotic formulas plus separately labelled finite illustrations."""
    specifications = [
        {"name": "orders_1_3_costs_1_0", "components": [
            {"component": "linear", "order": 1, "cost": "1"},
            {"component": "cubic", "order": 3, "cost": "0"}],
         "lengths": [1, 2, 4, 8, 16]},
        {"name": "orders_2_5_costs_half_quarter", "components": [
            {"component": "square", "order": 2, "cost": "1/2"},
            {"component": "fifth", "order": 5, "cost": "1/4"}],
         "lengths": [1, 2, 4, 8]},
        {"name": "same_order_2_costs_1_half", "components": [
            {"component": "left", "order": 2, "cost": "1"},
            {"component": "right", "order": 2, "cost": "1/2"}],
         "lengths": [1, 2, 4, 8]},
        {"name": "three_orders_1_2_3", "components": [
            {"component": "one", "order": 1, "cost": "1/3"},
            {"component": "two", "order": 2, "cost": "0"},
            {"component": "three", "order": 3, "cost": "1/2"}],
         "lengths": [1, 2, 4, 8]},
    ]
    families = []
    for specification in specifications:
        orders = [row["order"] for row in specification["components"]]
        costs = [Fraction(row["cost"]) for row in specification["components"]]
        total = sum(costs, Fraction(0))
        require(total > 0)
        highest = max(orders)
        lowest = min(orders)
        lowest_count = orders.count(lowest)
        highest_cost = max(cost for cost, order in zip(costs, orders) if order == highest)
        tau = Fraction((1 + highest_cost) ** (highest + 1), highest)
        time_coefficient = total / tau
        value_exponent = Fraction(highest + 1, lowest + 1)
        value_formula = (f"({total}*{lowest})/({lowest_count}*{lowest + 1}*"
                         f"({lowest}*{tau})^(1/{lowest + 1}))*n^-({highest + 1}/{lowest + 1})")
        ray_formula = (f"{lowest_count}*{lowest + 1}/{lowest}*"
                       f"({lowest}*{tau})^(1/{lowest + 1})*n^({highest + 1}/{lowest + 1})")
        rows = []
        for length in specification["lengths"]:
            current = analyze_target(adaptive_family_query(specification, length))["stages"][0]
            time = Fraction(current["common_time"])
            ray = Fraction(current["composite_optimal_ray"])
            require(Fraction(current["time_relative"]) == total / time)
            require(Fraction(current["value_relative"]) == total / ray)
            scaled_time = time / (tau * length ** (highest + 1))
            rows.append({"n": length, "common_time": current["common_time"],
                         "composite_optimal_ray": current["composite_optimal_ray"],
                         "time_relative": current["time_relative"],
                         "value_relative": current["value_relative"],
                         "time_over_tau_times_n_highest_plus_one": str(scaled_time),
                         "finite_row_is_limit_proof": False})
        family = {
            "name": specification["name"], "components": specification["components"],
            "highest_order": highest, "lowest_order": lowest,
            "lowest_order_component_count": lowest_count,
            "maximum_highest_order_cost": str(highest_cost), "tau": str(tau),
            "total_fixed_prefix_cost": str(total),
            "time_asymptotic": f"({tau})*n^{highest + 1}",
            "time_relative_asymptotic": f"({time_coefficient})*n^-{highest + 1}",
            "time_relative_order": f"Theta(n^-{highest + 1})",
            "ray_asymptotic": ray_formula,
            "value_relative_asymptotic": value_formula,
            "value_relative_order": f"Theta(n^-({highest + 1}/{lowest + 1}))",
            "time_relative_exponent": -(highest + 1),
            "value_relative_exponent": str(-value_exponent),
            "highest_order_controls_time_error": True,
            "lowest_order_controls_value_error": True,
            "rows": rows,
        }
        if highest == lowest:
            expected_time = highest * total / (1 + highest_cost) ** (highest + 1)
            expected_value = total * highest / (len(orders) * (highest + 1) * (1 + highest_cost))
            require(time_coefficient == expected_time)
            family["same_order_recovery"] = {
                "time_relative_coefficient": str(expected_time),
                "value_relative_coefficient": str(expected_value),
                "value_relative_order": "Theta(n^-1)",
            }
        if specification["name"] == "orders_1_3_costs_1_0":
            require((highest, lowest, lowest_count, highest_cost, tau) ==
                    (3, 1, 1, Fraction(0), Fraction(1, 3)))
            family["explicit_example"] = {
                "time_asymptotic": "n^4/3", "ray_asymptotic": "(2/sqrt(3))*n^2",
                "time_relative_asymptotic": "3*n^-4",
                "value_relative_asymptotic": "(sqrt(3)/2)*n^-2",
            }
        families.append(family)
    return {
        "families": families, "family_count": len(families),
        "row_count": sum(len(family["rows"]) for family in families),
        "general_cutoff_inversion": "kappa_a(t) ~ (a*t)^(1/(a+1))",
        "general_envelope_asymptotic": "G_a(t) ~ (a+1)/a*(a*t)^(1/(a+1))",
        "finite_rows_replace_general_limit_proof": False,
        "arbitrary_real_exponent_covered": False, "violation_count": 0,
    }


def external_examples():
    specifications = [
        ("zero_cost_reoptimized_exact", make_query([stage([("a", 0, 0), ("b", 0, 2)])])),
        ("positive_prefix_despite_reoptimization", make_query([
            stage([("a", "1/2", 0), ("b", 0, 2)])], level=1)),
        ("common_time_19_no_common_cutoff", make_query([
            stage([("a", 0, 3), ("b", 0, 1)])], components=(("a", 1), ("b", 2)))),
        ("heterogeneous_1_3", make_query([
            stage([("a", 1, 2), ("b", 0, 1)])], components=(("a", 1), ("b", 3)))),
        ("heterogeneous_3_1", make_query([
            stage([("a", 0, 1), ("b", "1/4", 2)])], components=(("a", 3), ("b", 1)))),
        ("three_components", make_query([stage([
            ("c", "1/4", 2), ("a", 0, 3), ("b", "1/2", 1)])], level=2,
            components=(("c", 3), ("a", 1), ("b", 2)))),
        ("multiple_stages", sample_query()),
        ("nonadaptive_cutoffs", make_query([stage([("a", 2, 0), ("b", 0, 0)])],
                                           components=(("a", 5), ("b", 1)))),
        ("empty_stages", make_query([], components=(("a", 5), ("b", 1)))),
    ]
    rows = []
    for name, query in specifications:
        result = analyze_target(query)
        if name == "zero_cost_reoptimized_exact":
            require(result["stages"][0]["total_gap"] == "0" and
                    result["stages"][0]["exact_optimal"] == "yes")
        elif name == "positive_prefix_despite_reoptimization":
            require(result["stages"][0]["total_gap"] == "1/2" and
                    result["stages"][0]["exact_optimal"] == "no" and
                    result["stages"][0]["stage_absolute_level"] == "member")
        elif name == "common_time_19_no_common_cutoff":
            current = result["stages"][0]
            require(current["common_time"] == "19")
            require([row["optimal_cutoffs"] for row in current["records"]] == [[3, 4], [2]])
            require(current["total_gap"] == "0" and Fraction(current["total_old_extra_gap"]) > 0)
        elif name == "three_components":
            require(result["stages"][0]["component_count"] == 3 and
                    [row["component"] for row in result["stages"][0]["records"]] == ["a", "b", "c"])
        elif name == "multiple_stages":
            require(result["counts"]["stage_count"] == 2)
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
    changed(["stages", 0, "records"], [])
    changed(["stages", 0, "records"], {})
    changed(["stages", 0, "records", 0, "component"], "unknown")
    changed(["stages", 0, "records", 0, "component"], "a")
    changed(["stages", 0, "records", 0, "prefix_cost"], "-1")
    changed(["stages", 0, "records", 0, "prefix_cost"], True)
    changed(["stages", 0, "records", 0, "independent_cutoff"], -1)
    changed(["stages", 0, "records", 0, "independent_cutoff"], True)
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
    missing_stage = clone()
    missing_stage["stages"][0]["records"] = missing_stage["stages"][0]["records"][:1]
    invalid.append(missing_stage)
    common_cutoff = clone()
    common_cutoff["stages"][0]["common_cutoff"] = 3
    invalid.append(common_cutoff)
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
        raw.replace(b'"level":"1"', b'"level":1.0'),
        raw.replace(b'"order":1', b'"order":1.0', 1),
        raw.replace(b'"independent_cutoff":3', b'"independent_cutoff":3.0', 1),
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
    envelopes = envelope_certificates()
    census = finite_heterogeneous_reoptimization_census()
    transport = adaptive_transport_certificates()
    rates = heterogeneous_rate_spectrum_certificates()
    examples = external_examples()
    invalid = invalid_input_audit()
    counterexample = common_cutoff_counterexample()
    require(envelopes["violation_count"] == census["violation_count"] ==
            transport["violation_count"] == rates["violation_count"] ==
            invalid["violation_count"] == 0)
    return {
        "schema": AUDIT_SCHEMA, "round": 88,
        "title": "异阶代数尾的共同时间逐组件重优化与自适应速率谱",
        "direct_previous_round": 87, "claims": CLAIM_IDS, "status": "PASS",
        "previous_round": {
            "round": 87, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round088_start": "FINAL_READONLY_SEAL_OK",
            "readback_status_at_round088_start": "POSTSEAL_INDEPENDENT_READBACK_OK",
        },
        "mathematical_model": {
            "orders": "a finite component table with one positive integer order per component",
            "finite_components": True, "heterogeneous_orders_allowed": True,
            "tail_increment": "r_{a,j}=(j+1)^-a-(j+2)^-a",
            "tail_remainder": "q_{a,k}=(k+1)^-a",
            "optimal_breakpoint_time": "T_{a,k}=1/r_{a,k}-1",
            "affine_line": "L_{a,k}(t)=k+(1+t)*q_{a,k}",
            "common_time": "max_alpha T_{a_alpha,k_alpha,n}",
            "canonical_optimal_cutoff": "kappa_a(t)=min{k>=0:t<=T_{a,k}}",
            "optimal_cutoffs_at_breakpoint": "k and k+1",
            "optimal_cutoffs_off_breakpoint": "the unique canonical cutoff",
            "optimal_envelope": "G_a(t)=kappa_a(t)+(1+t)*q_{a,kappa_a(t)}",
            "old_extra_gap": "L_{a,k}(t)-G_a(t)",
            "old_extra_gap_zero_iff_old_cutoff_optimal": True,
            "reoptimized_extra_gap": "0",
            "total_reoptimized_gap": "sum_alpha c_alpha",
            "arithmetic_records_do_not_prove_topological_convergence": True,
        },
        "exact_reoptimization_laws": {
            "adjacent_line_difference": "L_{a,k+1}(t)-L_{a,k}(t)=1-(1+t)*r_{a,k}",
            "adjacent_line_differences_strictly_increasing": True,
            "envelope_nondecreasing_in_time": True,
            "stage_exact_optimal_iff_total_prefix_cost_zero": True,
            "stage_absolute_level_compares_current_gap_only": True,
            "adaptive_own_time_bound": "a*2^(a+1)/n^(a+1)",
            "adaptive_own_value_bound": "1/n",
            "automatic_time_bound": "C_n/t_n<=sum_alpha a_alpha*2^(a_alpha+1)/n^(a_alpha+1)",
            "automatic_value_bound": "C_n/F_n<=p/n",
            "extra_cross_component_stale_condition_required": False,
            "original_candidates_preserved_without_reoptimization": False,
            "finite_stage_list_called_limit_proof": False,
        },
        "rate_spectrum_laws": {
            "highest_order": "A=max_alpha a_alpha",
            "lowest_order": "m=min_alpha a_alpha",
            "lowest_order_count": "s=#{alpha:a_alpha=m}",
            "highest_order_cost": "c_star=max{c_alpha:a_alpha=A}",
            "tau": "(1+c_star)^(A+1)/A",
            "time_asymptotic": "t_n~tau*n^(A+1)",
            "time_relative_asymptotic": "C/t_n~A*C/(1+c_star)^(A+1)*n^-(A+1)",
            "general_cutoff_inversion": "kappa_a(t)~(a*t)^(1/(a+1))",
            "general_envelope_asymptotic": "G_a(t)~(a+1)/a*(a*t)^(1/(a+1))",
            "ray_asymptotic": "F_n~s*(m+1)/m*(m*tau)^(1/(m+1))*n^((A+1)/(m+1))",
            "value_relative_order": "Theta(n^-((A+1)/(m+1)))",
            "highest_order_controls_time_error": True,
            "lowest_order_controls_value_error": True,
            "same_order_value_relative_order": "Theta(n^-1)",
        },
        "envelope_certificates": envelopes,
        "finite_heterogeneous_reoptimization_census": census,
        "adaptive_transport_certificates": transport,
        "heterogeneous_rate_spectrum_certificates": rates,
        "common_cutoff_counterexample": counterexample,
        "external_examples": examples, "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round088_target": False, "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "ordinary_analysis_proves_limits": False,
            "finite_target_audit_separately_named": True,
            "rate_spectrum_audit_separately_named": True,
            "adaptive_transport_audit_separately_named": True,
            "main_exponential_bracketing_and_integer_bisection": True,
            "independent_zero_based_monotone_scan": True,
            "independent_reverse_aggregation": True,
            "finite_samples_used_as_general_limit_proof": False,
        },
        "boundaries": {
            "round066_formal_objects_created": False, "previous_witnesses_modified": False,
            "round087_stale_kernel_theorem_rewritten": False,
            "round087_original_candidate_value_transport_claimed": False,
            "arbitrary_real_exponent_covered": False, "arbitrary_summable_tail_classified": False,
            "infinite_component_family_covered": False, "arbitrary_model_covered": False,
            "arbitrary_independent_time_series_synchronized": False,
            "heterogeneous_orders_share_one_optimal_common_cutoff_claimed": False,
            "round079_nonmarked_model_called_second_tail_family": False,
            "round080_gateway_modified": False, "round080_adapter_catalog_modified": False,
            "round085_stale_cutoff_module_modified": False,
            "round086_algebraic_tail_module_modified": False,
            "round087_general_algebraic_tail_module_modified": False,
            "stage_absolute_level_called_infinite_limit": False,
            "finite_stage_list_called_limit_proof": False,
            "next_round_authorized": False, "remote_upload_performed": False,
            "package_created": False,
        },
        "violation_count": 0,
    }


def audit_payload(audit):
    census = audit["finite_heterogeneous_reoptimization_census"]
    transport = audit["adaptive_transport_certificates"]
    rates = audit["heterogeneous_rate_spectrum_certificates"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 88, "claims": CLAIM_IDS, "status": audit["status"],
        "query_count": census["counts"]["query_count"],
        "component_record_count": census["counts"]["component_record_count"],
        "old_gap_identity_check_count": census["counts"]["old_gap_identity_check_count"],
        "reoptimized_gap_identity_check_count": census["counts"]["reoptimized_gap_identity_check_count"],
        "finite_line_envelope_check_count": census["counts"]["finite_line_envelope_check_count"],
        "ratio_check_count": census["counts"]["ratio_check_count"],
        "permutation_invariance_check_count": census["counts"]["permutation_invariance_check_count"],
        "absolute_member": census["counts"]["absolute_member"],
        "absolute_nonmember": census["counts"]["absolute_nonmember"],
        "exact_yes": census["counts"]["exact_yes"], "exact_no": census["counts"]["exact_no"],
        "census_rows_sha256": census["rows_sha256"],
        "envelope_row_count": audit["envelope_certificates"]["row_count"],
        "adaptive_transport_row_count": transport["row_count"],
        "rate_spectrum_family_count": rates["family_count"],
        "rate_spectrum_row_count": rates["row_count"],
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
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 88)
    require(saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    require(saved["direct_previous_round"] == 87)
    require(saved["previous_round"]["witness_sha256"] == PREVIOUS_WITNESS_SHA256)
    require(saved["violation_count"] == 0)
    require(saved["finite_heterogeneous_reoptimization_census"]["violation_count"] == 0)
    require(saved["heterogeneous_rate_spectrum_certificates"]["family_count"] == 4)
    require(saved["common_cutoff_counterexample"]["single_common_optimal_cutoff_exists"] is False)
    require(not saved["construction"]["reads_saved_round088_target"])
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
