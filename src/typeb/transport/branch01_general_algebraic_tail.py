"""Branch 01, round 087: general integer-order algebraic tails and sharp stale phases."""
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
WITNESS = ROOT / "见证/运输/branch01-general-algebraic-tail.json"
INPUT_SCHEMA = "typeb.branch01.general-algebraic-tail-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.general-algebraic-tail.result.v1"
AUDIT_SCHEMA = "typeb.branch01.general-algebraic-tail.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T214", "B01-T215"]
PREVIOUS_WITNESS_SHA256 = "2163e16c31307dc9e95fa5bce8e77e8cbf8f05fa84e999ddd39c5a1b34516c3f"
ORDERS = (1, 2, 3, 5)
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
    """q_{a,k}=(k+1)^-a."""
    order_value(order)
    cutoff_value(cutoff, "cutoff")
    return Fraction(1, (cutoff + 1) ** order)


def denominator(order, cutoff):
    """D_a(b)=1-(1+1/b)^-a, with b=cutoff+1."""
    b = cutoff + 1
    return 1 - Fraction(b ** order, (b + 1) ** order)


def tail_increment(order, index):
    cutoff_value(index, "index")
    return tail_remainder(order, index) - tail_remainder(order, index + 1)


def ray_quotient(order, cutoff):
    """S_{a,k}=q_{a,k}/r_{a,k}=1/D_a(k+1)."""
    return 1 / denominator(order, cutoff)


def tail_time(order, cutoff):
    """T_{a,k}=1/r_{a,k}-1=(k+1)^a/D_a(k+1)-1."""
    order_value(order)
    cutoff_value(cutoff, "cutoff")
    return (cutoff + 1) ** order / denominator(order, cutoff) - 1


def algebraic_ray(order, cutoff):
    """G_a(T_{a,k})=k+S_{a,k}."""
    return cutoff + ray_quotient(order, cutoff)


def stale_kernel(order, independent, common):
    require(0 <= independent <= common)
    lag = common - independent
    return ((1 + tail_time(order, common)) *
            (tail_remainder(order, independent) - tail_remainder(order, common)) - lag)


def normalized_kernel(order, independent, common):
    """N/D-r, with N=(1-r/b)^-a-1 and D=1-(1+1/b)^-a."""
    require(0 <= independent <= common)
    b = common + 1
    lag = common - independent
    numerator = Fraction(b ** order, (b - lag) ** order) - 1
    return numerator / denominator(order, common) - lag


def kernel_lower_bound(order, independent, common):
    order_value(order)
    lag = common - independent
    return Fraction((order + 1) * lag * lag, 2 * (common + 1))


def upper_constant(order):
    """U_a=a+B_a/a+B_a/2, B_a=2^(a+2)-4-2a."""
    order_value(order)
    extra = 2 ** (order + 2) - 4 - 2 * order
    return Fraction(order) + Fraction(extra, order) + Fraction(extra, 2)


def kernel_upper_bound(order, independent, common):
    lag = common - independent
    require(2 * lag <= common + 1)
    return upper_constant(order) * Fraction(lag * lag, common + 1)


def time_lower_bound(order, cutoff):
    """Conservative global bound T_{a,k}>=(k+1)^(a+1)/(a*2^(a+1))."""
    return Fraction((cutoff + 1) ** (order + 1), order * 2 ** (order + 1))


def adaptive_cutoff(length, cost):
    require(type(length) is int and length >= 1 and cost >= 0)
    return length + math.ceil(length * cost)


def adaptive_time_bound(order, length):
    order_value(order)
    require(type(length) is int and length >= 1)
    return Fraction(order * 2 ** (order + 1), length ** (order + 1))


def sharp_linear_lag_limit(order, proportion):
    """Limit of h_a/G_a when r/(K+1)->proportion in (0,1)."""
    order_value(order)
    require(type(proportion) is Fraction and 0 < proportion < 1)
    numerator = 1 / (1 - proportion) ** order - 1 - order * proportion
    return numerator / (order + 1)


def normalize_query(query):
    fields = {"schema", "components", "order", "level", "stages"}
    require(type(query) is dict and set(query) == fields, "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    require(type(query["components"]) is list and query["components"], "components")
    require(all(type(identifier) is str and bool(identifier)
                for identifier in query["components"]), "component ids")
    components = sorted(query["components"])
    require(len(set(components)) == len(components), "component ids must be unique")
    order = order_value(query["order"])
    level = exact_rational(query["level"], "level")
    require(level >= 0, "level must be nonnegative")
    expected = set(components)
    require(type(query["stages"]) is list, "stages must be a list")
    stages = []
    for raw_stage in query["stages"]:
        require(type(raw_stage) is dict and set(raw_stage) ==
                {"common_cutoff", "records"}, "stage fields")
        common = cutoff_value(raw_stage["common_cutoff"], "common cutoff")
        require(type(raw_stage["records"]) is list, "records must be a list")
        records = []
        identifiers = []
        for raw in raw_stage["records"]:
            require(type(raw) is dict and set(raw) ==
                    {"component", "prefix_cost", "independent_cutoff"}, "record fields")
            identifier = raw["component"]
            require(type(identifier) is str and identifier in expected,
                    "record component reference")
            identifiers.append(identifier)
            cost = exact_rational(raw["prefix_cost"], "prefix cost")
            require(cost >= 0, "prefix cost must be nonnegative")
            independent = cutoff_value(raw["independent_cutoff"], "independent cutoff")
            require(independent <= common, "independent cutoff must not exceed common cutoff")
            records.append({"component": identifier, "prefix_cost": str(cost),
                            "independent_cutoff": independent})
        require(len(identifiers) == len(components) and set(identifiers) == expected,
                "each stage must contain every component exactly once")
        records.sort(key=lambda row: row["component"])
        stages.append({"common_cutoff": common, "records": records})
    return {"schema": INPUT_SCHEMA, "components": components, "order": order,
            "level": str(level), "stages": stages}


def record_values(order, record, common):
    """Evaluate the affine candidate directly, then cross-check the normalized kernel."""
    cost = Fraction(record["prefix_cost"])
    independent = record["independent_cutoff"]
    lag = common - independent
    q = tail_remainder(order, independent)
    common_q = tail_remainder(order, common)
    own_time = tail_time(order, independent)
    common_time = tail_time(order, common)
    own_ray = algebraic_ray(order, independent)
    common_ray = algebraic_ray(order, common)
    own_gap = cost + independent + q + own_time * q - own_ray
    common_gap = cost + independent + q + common_time * q - common_ray
    overhead = stale_kernel(order, independent, common)
    require(own_gap == cost)
    require(common_gap == cost + overhead)
    require(overhead == normalized_kernel(order, independent, common))
    require(overhead >= 0 and (overhead == 0) == (lag == 0))
    return {
        "component": record["component"],
        "prefix_cost": str(cost),
        "independent_cutoff": independent,
        "common_cutoff": common,
        "lag": lag,
        "scaled_lag": str(Fraction(lag, common + 1)),
        "own_time": str(own_time),
        "own_optimal_ray": str(own_ray),
        "own_gap": str(cost),
        "own_time_relative": str(cost / own_time),
        "own_value_relative": str(cost / own_ray),
        "common_optimal_ray_per_component": str(common_ray),
        "tail_remainder_difference": str(q - common_q),
        "stale_overhead": str(overhead),
        "stale_overhead_lower_bound": str(kernel_lower_bound(order, independent, common)),
        "common_gap": str(common_gap),
        "common_time_relative": str(common_gap / common_time),
        "common_value_relative_per_component": str(common_gap / common_ray),
        "resynchronized": lag == 0,
    }


def analyze_stage(order, stage_value, level, index):
    common = stage_value["common_cutoff"]
    records = [record_values(order, record, common) for record in stage_value["records"]]
    count = len(records)
    prefix = sum((Fraction(row["prefix_cost"]) for row in records), Fraction(0))
    overhead = sum((Fraction(row["stale_overhead"]) for row in records), Fraction(0))
    gap = sum((Fraction(row["common_gap"]) for row in records), Fraction(0))
    require(gap == prefix + overhead)
    ray = count * algebraic_ray(order, common)
    time = tail_time(order, common)
    exact = gap == 0
    require(exact == (prefix == 0 and all(row["lag"] == 0 for row in records)))
    return {
        "stage": index,
        "common_cutoff": common,
        "common_time": str(time),
        "component_count": count,
        "records": records,
        "total_prefix_cost": str(prefix),
        "total_stale_overhead": str(overhead),
        "total_gap": str(gap),
        "composite_optimal_ray": str(ray),
        "time_relative": str(gap / time),
        "value_relative": str(gap / ray),
        "stage_absolute_level": "member" if gap <= level else "nonmember",
        "exact_optimal": "yes" if exact else "no",
        "all_resynchronized": all(row["resynchronized"] for row in records),
        "finite_stage_limit_claimed": False,
    }


def analyze_target(query):
    normalized = normalize_query(query)
    order = normalized["order"]
    level = Fraction(normalized["level"])
    stages = [analyze_stage(order, stage_value, level, index)
              for index, stage_value in enumerate(normalized["stages"], 1)]
    counts = {
        "stage_count": len(stages),
        "component_record_count": sum(value["component_count"] for value in stages),
        "absolute_member": sum(value["stage_absolute_level"] == "member" for value in stages),
        "absolute_nonmember": sum(value["stage_absolute_level"] == "nonmember" for value in stages),
        "exact_yes": sum(value["exact_optimal"] == "yes" for value in stages),
        "exact_no": sum(value["exact_optimal"] == "no" for value in stages),
        "resynchronized_stage_count": sum(value["all_resynchronized"] for value in stages),
        "stale_stage_count": sum(not value["all_resynchronized"] for value in stages),
    }
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "semantics": "same-order marked-edge algebraic-tail candidates at exact optimal breakpoints",
        "stages": stages,
        "counts": counts,
        "ordinary_analysis_proves_asymptotic_recovery": False,
        "topological_convergence_inferred_from_arithmetic_records": False,
        "construction_reads_saved_target": False,
        "solver_used": False,
    }


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def stage(common, rows):
    return {"common_cutoff": common, "records": [
        {"component": identifier, "prefix_cost": str(cost), "independent_cutoff": independent}
        for identifier, cost, independent in rows]}


def make_query(stages=None, level=0, components=("a", "b"), order=2):
    return {"schema": INPUT_SCHEMA, "components": list(components), "order": order_value(order),
            "level": str(level), "stages": list(stages or [])}


def two_component_query(independent, common, cost=0, level=0, common_cost=0, order=2):
    return make_query([stage(common, [("a", cost, independent),
                                      ("b", common_cost, common)])], level, order=order)


def sample_query():
    return make_query([
        stage(3, [("a", "1/2", 2), ("b", 0, 3)]),
        stage(4, [("b", "1/4", 4), ("a", 0, 1)]),
    ], level=1, order=2)


def breakpoint_certificates():
    rows = []
    check_count = 0
    for order in ORDERS:
        for cutoff in range(6):
            time = tail_time(order, cutoff)
            ray = algebraic_ray(order, cutoff)
            values = []
            for candidate in range(cutoff + 4):
                value = candidate + (1 + time) * tail_remainder(order, candidate)
                values.append(value)
                require(value >= ray)
                check_count += 1
            minimizers = [index for index, value in enumerate(values) if value == ray]
            require(minimizers == [cutoff, cutoff + 1])
            for start in range(cutoff + 1):
                partial = sum((tail_increment(order, index)
                               for index in range(start, cutoff + 5)), Fraction(0))
                require(partial == tail_remainder(order, start) -
                        tail_remainder(order, cutoff + 5))
                check_count += 1
            require(time >= time_lower_bound(order, cutoff))
            require(cutoff + 1 <= ray <= 2 * (cutoff + 1))
            if cutoff:
                require(tail_time(order, cutoff - 1) < time)
                require(tail_increment(order, cutoff - 1) > tail_increment(order, cutoff))
            rows.append({
                "order": order, "cutoff": cutoff, "time": str(time), "ray": str(ray),
                "finite_candidate_range": [0, cutoff + 3],
                "finite_minimizers": minimizers,
                "proved_global_adjacent_optimal_cutoffs": [cutoff, cutoff + 1],
                "time_minus_global_lower_bound": str(time - time_lower_bound(order, cutoff)),
                "ray_quotient": str(ray_quotient(order, cutoff)),
            })
            check_count += 3
    return {"rows": rows, "breakpoint_count": len(rows), "orders": list(ORDERS),
            "check_count": check_count,
            "finite_minimizer_checks_replace_global_proof": False, "violation_count": 0}


def finite_general_algebraic_tail_census():
    """Named finite target audit; it does not manufacture or replace general proofs."""
    keys = (
        "query_count", "stage_count", "component_record_count",
        "own_gap_identity_check_count", "kernel_identity_check_count",
        "normalized_kernel_check_count", "nonnegative_overhead_check_count",
        "zero_overhead_iff_synchronized_check_count", "kernel_lower_bound_check_count",
        "kernel_upper_bound_check_count", "time_envelope_check_count",
        "value_lower_envelope_check_count", "value_upper_envelope_check_count",
        "composite_gap_check_count", "ratio_check_count", "absolute_answer_check_count",
        "exact_answer_check_count", "permutation_invariance_check_count",
        "absolute_member", "absolute_nonmember", "exact_yes", "exact_no",
        "resynchronized_stage_count", "stale_stage_count",
    )
    counts = dict.fromkeys(keys, 0)
    rows = []
    for order in ORDERS:
        for left_k, right_k in itertools.product(range(3), repeat=2):
            for common in range(max(left_k, right_k), max(left_k, right_k) + 4):
                for left_cost, right_cost in itertools.product(COSTS, repeat=2):
                    base = make_query([stage(common, [("a", left_cost, left_k),
                                                      ("b", right_cost, right_k)])], order=order)
                    for level in LEVELS:
                        query = dict(base, level=str(level))
                        result = analyze_target(query)
                        current = result["stages"][0]
                        counts["query_count"] += 1
                        counts["stage_count"] += 1
                        counts["component_record_count"] += 2
                        counts["absolute_" + current["stage_absolute_level"]] += 1
                        counts["exact_" + current["exact_optimal"]] += 1
                        counts["resynchronized_stage_count"] += int(current["all_resynchronized"])
                        counts["stale_stage_count"] += int(not current["all_resynchronized"])
                        direct_values = []
                        kernel_values = []
                        for row in current["records"]:
                            cost = Fraction(row["prefix_cost"])
                            independent = row["independent_cutoff"]
                            lag = row["lag"]
                            q = tail_remainder(order, independent)
                            own = (cost + independent + q + tail_time(order, independent) * q
                                   - algebraic_ray(order, independent))
                            require(own == cost == Fraction(row["own_gap"]))
                            counts["own_gap_identity_check_count"] += 1
                            direct = (cost + independent + q + tail_time(order, common) * q
                                      - algebraic_ray(order, common))
                            kernel = cost + stale_kernel(order, independent, common)
                            require(direct == kernel == Fraction(row["common_gap"]))
                            require(stale_kernel(order, independent, common) ==
                                    normalized_kernel(order, independent, common))
                            counts["kernel_identity_check_count"] += 1
                            counts["normalized_kernel_check_count"] += 1
                            direct_values.append(direct)
                            kernel_values.append(kernel)
                            overhead = Fraction(row["stale_overhead"])
                            require(overhead >= 0 and (overhead == 0) == (lag == 0))
                            counts["nonnegative_overhead_check_count"] += 1
                            counts["zero_overhead_iff_synchronized_check_count"] += 1
                            require(overhead >= kernel_lower_bound(order, independent, common))
                            counts["kernel_lower_bound_check_count"] += 1
                            if 2 * lag <= common + 1:
                                require(overhead <= kernel_upper_bound(order, independent, common))
                                counts["kernel_upper_bound_check_count"] += 1
                            require(overhead / tail_time(order, common) <=
                                    2 ** order * tail_remainder(order, independent))
                            counts["time_envelope_check_count"] += 1
                            scaled_lag = Fraction(lag, common + 1)
                            require(overhead / algebraic_ray(order, common) >=
                                    Fraction(order + 1, 4) * scaled_lag ** 2)
                            counts["value_lower_envelope_check_count"] += 1
                            if 2 * lag <= common + 1:
                                require(overhead / algebraic_ray(order, common) <=
                                        upper_constant(order) * scaled_lag ** 2)
                                counts["value_upper_envelope_check_count"] += 1
                            require(Fraction(row["own_time_relative"]) ==
                                    cost / tail_time(order, independent))
                            require(Fraction(row["own_value_relative"]) ==
                                    cost / algebraic_ray(order, independent))
                            require(Fraction(row["common_time_relative"]) ==
                                    direct / tail_time(order, common))
                            require(Fraction(row["common_value_relative_per_component"]) ==
                                    direct / algebraic_ray(order, common))
                            counts["ratio_check_count"] += 4
                        total = sum(direct_values, Fraction(0))
                        require(total == sum(kernel_values, Fraction(0)) ==
                                Fraction(current["total_gap"]))
                        require(Fraction(current["total_prefix_cost"]) +
                                Fraction(current["total_stale_overhead"]) == total)
                        counts["composite_gap_check_count"] += 2
                        require(Fraction(current["time_relative"]) ==
                                total / tail_time(order, common))
                        require(Fraction(current["value_relative"]) ==
                                total / (2 * algebraic_ray(order, common)))
                        counts["ratio_check_count"] += 2
                        expected_absolute = "member" if total <= level else "nonmember"
                        expected_exact = ("yes" if left_cost + right_cost == 0 and
                                          left_k == right_k == common else "no")
                        require(current["stage_absolute_level"] == expected_absolute)
                        require(current["exact_optimal"] == expected_exact)
                        counts["absolute_answer_check_count"] += 1
                        counts["exact_answer_check_count"] += 1
                        shuffled = make_query([stage(common, [("b", right_cost, right_k),
                                                              ("a", left_cost, left_k)])],
                                              level, ("b", "a"), order)
                        require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(result))
                        counts["permutation_invariance_check_count"] += 1
                        rows.append({
                            "order": order, "left_cutoff": left_k, "right_cutoff": right_k,
                            "common_cutoff": common, "left_cost": str(left_cost),
                            "right_cost": str(right_cost), "level": str(level),
                            "lags": [row["lag"] for row in current["records"]],
                            "prefix": current["total_prefix_cost"],
                            "overhead": current["total_stale_overhead"],
                            "gap": current["total_gap"],
                            "time_relative": current["time_relative"],
                            "value_relative": current["value_relative"],
                            "absolute": current["stage_absolute_level"],
                            "exact": current["exact_optimal"],
                        })
    require(counts["query_count"] == len(rows) == 1152)
    rows.sort(key=canonical_bytes)
    return {
        "counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
        "orders": list(ORDERS), "independent_cutoff_grid": [0, 1, 2],
        "extra_common_lags": [0, 1, 2, 3],
        "cost_options": [str(value) for value in COSTS],
        "levels": [str(value) for value in LEVELS],
        "ordinary_analysis_enumerates_sequences_or_limits": False,
        "finite_grid_replaces_general_proof": False, "violation_count": 0,
    }


def adaptive_cutoff_certificates():
    rows = []
    rate_rows = []
    for order in ORDERS:
        for family in ("zero", "unit", "vanishing", "polynomial_n"):
            for length in range(1, 6):
                if family == "zero":
                    cost = Fraction(0)
                elif family == "unit":
                    cost = Fraction(1)
                elif family == "vanishing":
                    cost = Fraction(1, length)
                else:
                    cost = Fraction(length)
                cutoff = adaptive_cutoff(length, cost)
                if family == "zero":
                    require(cutoff == length)
                elif family == "unit":
                    require(cutoff == 2 * length)
                elif family == "vanishing":
                    require(cutoff == length + 1)
                else:
                    require(cutoff == length + length ** 2)
                row = record_values(order, {"component": "a", "prefix_cost": str(cost),
                                            "independent_cutoff": cutoff}, cutoff)
                time_ratio = Fraction(row["own_time_relative"])
                value_ratio = Fraction(row["own_value_relative"])
                time_bound = adaptive_time_bound(order, length)
                require(Fraction(row["own_gap"]) == cost)
                require(time_ratio <= time_bound)
                require(value_ratio <= Fraction(1, length))
                require(tail_time(order, cutoff) >= time_lower_bound(order, cutoff))
                rows.append({
                    "order": order, "family": family, "length": length,
                    "prefix_cost": str(cost), "cutoff": cutoff, "time": row["own_time"],
                    "ray": row["own_optimal_ray"], "gap": row["own_gap"],
                    "time_relative": str(time_ratio), "value_relative": str(value_ratio),
                    "time_reference_bound": str(time_bound),
                    "value_reference_bound": str(Fraction(1, length)),
                })
                if family == "unit":
                    geometric_time_ratio = Fraction(1, 2 ** cutoff)
                    geometric_ray = cutoff + 1 + Fraction(1, 2 ** cutoff)
                    rate_rows.append({
                        "order": order, "length": length, "common_cutoff_rule": cutoff,
                        "algebraic_time_relative": str(time_ratio),
                        "geometric_time_relative": str(geometric_time_ratio),
                        "algebraic_value_relative": str(value_ratio),
                        "geometric_value_relative": str(1 / geometric_ray),
                    })
    return {
        "rows": rows, "row_count": len(rows), "fixed_unit_cost_rate_comparison": rate_rows,
        "uniform_own_time_bound": "c/T_{a,k_n} <= a*2^(a+1)/n^(a+1)",
        "uniform_own_value_bound": "c/G_a(T_{a,k_n}) <= 1/n",
        "fixed_positive_cost_time_order": "Theta(n^-(a+1))",
        "fixed_positive_cost_time_coefficient": "a*c/(1+c)^(a+1)",
        "fixed_positive_cost_value_order": "Theta(n^-1)",
        "fixed_positive_cost_value_coefficient": "a*c/((a+1)(1+c))",
        "fixed_positive_cost_geometric_time_order": "exponential in n",
        "finite_rows_replace_limit_proof": False, "violation_count": 0,
    }


def family_row(order, name, parameter, independent, common, cost=0, common_cost=0):
    result = analyze_target(two_component_query(independent, common, cost, 0,
                                                common_cost, order))
    current = result["stages"][0]
    first = current["records"][0]
    return {
        "order": order, "name": name, "parameter": str(parameter),
        "independent_cutoff": independent, "common_cutoff": common,
        "lag": first["lag"], "prefix_cost": current["total_prefix_cost"],
        "stale_overhead": current["total_stale_overhead"],
        "gap": current["total_gap"], "time_relative": current["time_relative"],
        "value_relative": current["value_relative"], "exact": current["exact_optimal"],
    }


def sharp_linear_phase_certificates():
    rows = []
    for order in ORDERS:
        for proportion in (Fraction(1, 4), Fraction(1, 2)):
            limit = sharp_linear_lag_limit(order, proportion)
            for multiplier in (4, 8, 16):
                b = 4 * multiplier
                lag = int(b * proportion)
                common = b - 1
                independent = common - lag
                row = family_row(order, "linear_phase", multiplier,
                                 independent, common)
                ratio = Fraction(row["stale_overhead"]) / algebraic_ray(order, common)
                composite_limit = limit / 2
                require(Fraction(row["value_relative"]) == ratio / 2)
                require(ratio > 0 and limit > 0)
                rows.append({
                    "order": order, "proportion": str(proportion), "b": b,
                    "lag": lag, "independent_cutoff": independent,
                    "common_cutoff": common,
                    "per_component_value_relative": str(ratio),
                    "proved_per_component_limit": str(limit),
                    "proved_two_component_composite_limit": str(composite_limit),
                    "finite_row_is_limit_proof": False,
                })
    return {"rows": rows, "row_count": len(rows),
            "limit_formula": "L_a(x)=((1-x)^-a-1-a*x)/(a+1)",
            "square_half_specialization_per_component": str(Fraction(2, 3)),
            "square_half_specialization_composite": str(Fraction(1, 3)),
            "finite_rows_replace_general_limit_proof": False}


def asymptotic_recovery_certificates():
    """Analytic sequences; listed finite rows illustrate but never prove limits."""
    specifications = [
        {"name": "synchronized", "parameters": list(range(1, 6)),
         "rule": lambda n: (n, n, 0, 0), "cutoff_rule": "k=K=n",
         "prefix_rule": "0", "gap_rule": "0", "time_rule": "0", "value_rule": "0",
         "eventually_exact": True, "bounded_lag": True},
        {"name": "vanishing_prefix_synchronized", "parameters": list(range(1, 6)),
         "rule": lambda n: (n, n, Fraction(1, n), 0), "cutoff_rule": "k=K=n",
         "prefix_rule": "1/n", "gap_rule": "0", "time_rule": "0", "value_rule": "0",
         "eventually_exact": False, "bounded_lag": True},
        {"name": "fixed_lag_three_absolute_zero", "parameters": list(range(3, 8)),
         "rule": lambda n: (n, n + 3, 0, 0), "cutoff_rule": "k=n, K=n+3",
         "prefix_rule": "0", "gap_rule": "0", "time_rule": "0", "value_rule": "0",
         "eventually_exact": False, "bounded_lag": True},
        {"name": "unbounded_log_lag_absolute_zero", "parameters": list(range(1, 6)),
         "rule": lambda m: (2 ** m - m, 2 ** m, 0, 0), "cutoff_rule": "K=2^m, k=K-m",
         "prefix_rule": "0", "gap_rule": "0", "time_rule": "0", "value_rule": "0",
         "eventually_exact": False, "bounded_lag": False},
        {"name": "critical_square_root_lag_value_only", "parameters": list(range(2, 6)),
         "rule": lambda m: (m ** 4 - m ** 2, m ** 4, 0, 0),
         "cutoff_rule": "K=m^4, r=m^2", "prefix_rule": "0",
         "gap_rule": "(a+1)/2", "time_rule": "0", "value_rule": "0",
         "eventually_exact": False, "bounded_lag": False},
        {"name": "supercritical_lag_value_only", "parameters": list(range(2, 5)),
         "rule": lambda m: (m ** 6 - m ** 4, m ** 6, 0, 0),
         "cutoff_rule": "K=m^6, r=m^4", "prefix_rule": "0",
         "gap_rule": "infinity", "time_rule": "0", "value_rule": "0",
         "eventually_exact": False, "bounded_lag": False},
        {"name": "linear_half_lag_time_only_positive_value_limit", "parameters": list(range(1, 7)),
         "rule": lambda n: (n, 2 * n, 0, 0), "cutoff_rule": "k=n, K=2n",
         "prefix_rule": "0", "gap_rule": "infinity", "time_rule": "0",
         "value_rule": "L_a(1/2)/2 composite; L_a(1/2) per component",
         "eventually_exact": False, "bounded_lag": False},
        {"name": "fixed_cutoff_time_failure", "parameters": list(range(1, 7)),
         "rule": lambda n: (0, n, 0, 0), "cutoff_rule": "k=0, K=n",
         "prefix_rule": "0", "gap_rule": "infinity", "time_rule": "1",
         "value_rule": "infinity", "eventually_exact": False, "bounded_lag": False},
        {"name": "adaptive_polynomial_latest_common_value_failure", "parameters": list(range(1, 6)),
         "rule": lambda n: (n, n + n ** 2, 0, n),
         "cutoff_rule": "k_1=n, k_2=K=n+n^2, c_1=0, c_2=n",
         "prefix_rule": "component costs 0 and n", "gap_rule": "infinity",
         "time_rule": "0", "value_rule": "infinity",
         "eventually_exact": False, "bounded_lag": False},
    ]
    families = []
    for order in ORDERS:
        for specification in specifications:
            name = specification["name"]
            rows = []
            for parameter in specification["parameters"]:
                independent, common, cost, common_cost = specification["rule"](parameter)
                row = family_row(order, name, parameter, independent, common,
                                 cost, common_cost)
                lag = row["lag"]
                gap = Fraction(row["gap"])
                overhead = Fraction(row["stale_overhead"])
                b = common + 1
                require(overhead >= kernel_lower_bound(order, independent, common))
                if 2 * lag <= b:
                    require(overhead <= kernel_upper_bound(order, independent, common))
                if name == "synchronized":
                    require(gap == 0 and row["exact"] == "yes")
                elif name == "vanishing_prefix_synchronized":
                    require(gap == Fraction(1, parameter) and row["exact"] == "no")
                elif name == "fixed_lag_three_absolute_zero":
                    require(lag == 3 and gap == overhead and gap > 0)
                elif name == "unbounded_log_lag_absolute_zero":
                    require(lag == parameter and common == 2 ** parameter)
                    require(Fraction(lag * lag, b) <=
                            Fraction(parameter ** 2, 2 ** parameter))
                elif name == "critical_square_root_lag_value_only":
                    require(lag == parameter ** 2 and common == parameter ** 4)
                    require(Fraction(lag * lag, b) < 1)
                    require(Fraction(lag, b) < Fraction(1, parameter ** 2))
                elif name == "supercritical_lag_value_only":
                    require(lag == parameter ** 4 and common == parameter ** 6)
                    require(overhead >= kernel_lower_bound(order, independent, common))
                elif name == "linear_half_lag_time_only_positive_value_limit":
                    require(independent == parameter and common == 2 * parameter and
                            lag == parameter)
                    require(Fraction(row["value_relative"]) >=
                            Fraction(order + 1, 8) * Fraction(lag, b) ** 2)
                elif name == "fixed_cutoff_time_failure":
                    require(independent == 0 and lag == common)
                    require(Fraction(row["time_relative"]) > 0)
                elif name == "adaptive_polynomial_latest_common_value_failure":
                    require(common == adaptive_cutoff(parameter, Fraction(parameter)))
                    require(independent == parameter and common_cost == parameter)
                    require(Fraction(row["prefix_cost"]) == parameter)
                    own = record_values(order, {"component": "b", "prefix_cost": str(parameter),
                                                "independent_cutoff": common}, common)
                    require(Fraction(own["own_time_relative"]) <=
                            adaptive_time_bound(order, parameter))
                    require(Fraction(own["own_value_relative"]) <= Fraction(1, parameter))
                    row["own_second_time_relative"] = own["own_time_relative"]
                    row["own_second_value_relative"] = own["own_value_relative"]
                    row["own_relative_certificates_vanish_by_general_bounds"] = True
                rows.append(row)
            if name == "critical_square_root_lag_value_only":
                gap_limit = str(Fraction(order + 1, 2))
            else:
                gap_limit = specification["gap_rule"]
            if name == "linear_half_lag_time_only_positive_value_limit":
                limit = sharp_linear_lag_limit(order, Fraction(1, 2))
                value_limit = f"{limit / 2} composite; {limit} per component"
            else:
                value_limit = specification["value_rule"]
            families.append({
                "order": order, "name": name, "cutoff_rule": specification["cutoff_rule"],
                "prefix_cost_rule": specification["prefix_rule"],
                "gap_limit": gap_limit, "time_relative_limit": specification["time_rule"],
                "value_relative_limit": value_limit,
                "eventually_exact": specification["eventually_exact"],
                "bounded_lag": specification["bounded_lag"], "rows": rows,
            })
    by_name = {(row["order"], row["name"]): row for row in families}
    for order in ORDERS:
        require(by_name[order, "fixed_lag_three_absolute_zero"]["gap_limit"] == "0")
        require(by_name[order, "unbounded_log_lag_absolute_zero"]["gap_limit"] == "0")
        require(not by_name[order, "unbounded_log_lag_absolute_zero"]["bounded_lag"])
        require(by_name[order, "critical_square_root_lag_value_only"]["gap_limit"] ==
                str(Fraction(order + 1, 2)))
        require(by_name[order, "supercritical_lag_value_only"]["gap_limit"] == "infinity")
        adaptive = by_name[order, "adaptive_polynomial_latest_common_value_failure"]
        require(adaptive["time_relative_limit"] == "0" and
                adaptive["value_relative_limit"] == "infinity")
    phases = sharp_linear_phase_certificates()
    return {
        "families": families, "family_count_per_order": len(specifications),
        "family_order_row_count": len(families),
        "sharp_linear_phase_certificates": phases,
        "sublinear_lag_kernel_equivalent":
            "h_a ~ (a+1)*r*(r+1)/(2b) when b->infinity, r>0 and r/b->0",
        "zero_absolute_overhead_iff_lag_squared_over_common_plus_one_vanishes": True,
        "time_recovery_iff_all_independent_cutoffs_diverge_under_local_time_certificates": True,
        "value_recovery_iff_scaled_lags_vanish_under_local_value_certificates": True,
        "latest_common_time_makes_original_adaptive_time_transport_automatic": True,
        "original_adaptive_cutoffs_make_value_transport_automatic": False,
        "polynomial_prefix_cost_counterexample_satisfies_own_value_certificates": True,
        "bounded_lag_sufficient_but_not_necessary_for_zero_absolute_error": True,
        "unbounded_lag_can_still_have_zero_absolute_error": True,
        "geometric_round085_lag_at_most_one_rule_carried_over": False,
        "finite_rows_replace_general_limit_proof": False, "violation_count": 0,
    }


def external_examples():
    specifications = [
        ("resynchronized_exact", two_component_query(3, 3, 0, 0)),
        ("positive_prefix_despite_sync", two_component_query(3, 3, "1/2", "1/2")),
        ("simplest_stale_order1", two_component_query(0, 1, order=1)),
        ("simplest_stale_order2", two_component_query(0, 1, order=2)),
        ("simplest_stale_order3", two_component_query(0, 1, order=3)),
        ("fixed_lag_three_order5", two_component_query(3, 6, 0, 1, order=5)),
        ("unbounded_log_lag_sample", two_component_query(12, 16, 0, 2, order=3)),
        ("critical_square_root_sample", two_component_query(72, 81, 0, 4, order=2)),
        ("supercritical_sample", two_component_query(48, 64, 0, 4, order=1)),
        ("fixed_cutoff", two_component_query(0, 4, 0, 0, order=5)),
        ("three_components", make_query([stage(5, [
            ("c", "1/4", 5), ("a", 0, 3), ("b", "1/2", 4)])], 2, ("c", "a", "b"), 1)),
        ("multiple_stages", sample_query()),
        ("empty_stages", make_query([], 0, order=5)),
    ]
    rows = []
    for name, query in specifications:
        result = analyze_target(query)
        if name == "resynchronized_exact":
            require(result["stages"][0]["total_gap"] == "0" and
                    result["stages"][0]["exact_optimal"] == "yes")
        elif name == "positive_prefix_despite_sync":
            require(result["stages"][0]["total_gap"] == "1/2" and
                    result["stages"][0]["exact_optimal"] == "no")
        elif name.startswith("simplest_stale_order"):
            expected = {1: "2", 2: "22/5", 3: "170/19"}[query["order"]]
            require(result["stages"][0]["total_stale_overhead"] == expected)
        elif name == "fixed_lag_three_order5":
            require(result["stages"][0]["records"][0]["lag"] == 3)
        elif name == "unbounded_log_lag_sample":
            require(result["stages"][0]["records"][0]["lag"] == 4)
        elif name == "critical_square_root_sample":
            require(result["stages"][0]["records"][0]["lag"] == 9)
        elif name == "supercritical_sample":
            require(result["stages"][0]["records"][0]["lag"] == 16)
        elif name == "fixed_cutoff":
            require(result["stages"][0]["records"][0]["independent_cutoff"] == 0)
        elif name == "three_components":
            require(result["stages"][0]["component_count"] == 3 and
                    [row["component"] for row in result["stages"][0]["records"]] ==
                    ["a", "b", "c"])
        elif name == "multiple_stages":
            require(result["counts"]["stage_count"] == 2)
            require(result["stages"][0]["total_gap"] == "269/162")
            require(result["stages"][1]["total_gap"] == "635/44")
        elif name == "empty_stages":
            require(result["stages"] == [] and result["counts"]["stage_count"] == 0)
        rows.append({"name": name, "query": query, "stages": result["stages"],
                     "counts": result["counts"]})
    canonical = analyze_target(specifications[11][1])
    shuffled = json.loads(canonical_bytes(specifications[11][1]))
    shuffled["components"].reverse()
    for current in shuffled["stages"]:
        current["records"].reverse()
    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(canonical))
    return {
        "rows": rows, "row_count": len(rows), "rows_sha256": sha256(canonical_bytes(rows)),
        "component_and_record_order_permutation_invariant": True,
        "stage_order_is_semantic": True, "empty_stages_prove_no_limit": True,
    }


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
    changed(["components", 0], "b")
    changed(["components", 0], True)
    changed(["order"], 0)
    changed(["order"], True)
    changed(["order"], "2")
    changed(["level"], "-1")
    changed(["level"], True)
    changed(["stages"], {})
    changed(["stages", 0, "common_cutoff"], -1)
    changed(["stages", 0, "common_cutoff"], True)
    changed(["stages", 0, "records"], [])
    changed(["stages", 0, "records", 0, "component"], "unknown")
    changed(["stages", 0, "records", 0, "component"], "b")
    changed(["stages", 0, "records", 0, "prefix_cost"], "-1")
    changed(["stages", 0, "records", 0, "prefix_cost"], True)
    changed(["stages", 0, "records", 0, "independent_cutoff"], -1)
    changed(["stages", 0, "records", 0, "independent_cutoff"], True)
    changed(["stages", 0, "records", 0, "independent_cutoff"], 4)
    for path in ((), ("stages", 0), ("stages", 0, "records", 0)):
        query = clone()
        target = query
        for key in path:
            target = target[key]
        target["extra"] = 0
        invalid.append(query)
    missing_order = clone()
    del missing_order["order"]
    invalid.append(missing_order)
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
        raw.replace(b'"order":2', b'"order":2,"order":2'),
        raw.replace(b'"prefix_cost":"1/2"', b'"prefix_cost":"1/2","prefix_cost":"1/2"', 1),
        raw.replace(b'"level":"1"', b'"level":1.0'),
        raw.replace(b'"order":2', b'"order":2.0'),
        raw.replace(b'"independent_cutoff":2', b'"independent_cutoff":2.0', 1),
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
    breakpoints = breakpoint_certificates()
    census = finite_general_algebraic_tail_census()
    adaptive = adaptive_cutoff_certificates()
    asymptotic = asymptotic_recovery_certificates()
    examples = external_examples()
    invalid = invalid_input_audit()
    require(breakpoints["violation_count"] == census["violation_count"] ==
            adaptive["violation_count"] == asymptotic["violation_count"] ==
            invalid["violation_count"] == 0)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 87,
        "title": "一般正整数阶代数尾的自适应、失步恢复与锐利相变",
        "direct_previous_round": 86,
        "claims": CLAIM_IDS,
        "status": "PASS",
        "previous_round": {
            "round": 86, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round087_start": "FINAL_READONLY_SEAL_OK",
            "readback_status_at_round087_start": "POSTSEAL_INDEPENDENT_READBACK_OK",
        },
        "mathematical_model": {
            "order": "one fixed positive integer a per query",
            "finite_components": True,
            "all_components_share_order_and_common_breakpoint": True,
            "tail_edges": "x_j:(1,0), y_j:(r_{a,j},r_{a,j}), j>=0",
            "tail_increment": "r_{a,j}=(j+1)^-a-(j+2)^-a",
            "tail_remainder": "q_{a,k}=(k+1)^-a",
            "common_integer_cutoff_at_least_every_independent_cutoff": True,
            "optimal_breakpoint_time": "T_{a,k}=(k+1)^a/D_a(k+1)-1",
            "D_definition": "D_a(b)=1-(1+1/b)^-a",
            "ray_quotient": "S_{a,k}=1/D_a(k+1)",
            "ray_per_component": "G_a(T_{a,k})=k+S_{a,k}",
            "adjacent_optimal_cutoffs_at_T_a_k": "k and k+1",
            "global_time_lower_bound": "T_{a,k}>=(k+1)^(a+1)/(a*2^(a+1))",
            "ray_envelope": "K+1<=G_a(T_{a,K})<=2(K+1)",
            "old_candidate_base": "c+k+q_{a,k}",
            "old_candidate_direction": "q_{a,k}",
            "own_gap": "c",
            "stale_kernel": "h_a(k,K)=(1+T_{a,K})(q_{a,k}-q_{a,K})-(K-k)",
            "normalized_stale_kernel": "((1-r/b)^-a-1)/D_a(b)-r",
            "total_gap": "sum(c_alpha)+sum(h_a(k_alpha,K))",
            "arithmetic_records_do_not_prove_topological_convergence": True,
        },
        "exact_recovery_laws": {
            "overhead_strictly_positive_iff_lag_positive": True,
            "stage_gap_zero_iff_zero_prefix_costs_and_zero_lags": True,
            "kernel_lower_bound": "h_a >= (a+1)r^2/(2(K+1))",
            "kernel_upper_bound_when_2r_at_most_K_plus_1":
                "h_a <= U_a*r^2/(K+1), U_a=a+B_a/a+B_a/2, B_a=2^(a+2)-4-2a",
            "time_envelope": "h_a/T_{a,K} <= 2^a*q_{a,k}",
            "value_lower_envelope": "h_a/G_a(T_{a,K}) >= (a+1)/4*(r/(K+1))^2",
            "value_upper_envelope_in_applicable_region":
                "h_a/G_a(T_{a,K}) <= U_a*(r/(K+1))^2",
            "stale_overhead_tends_zero_iff_r_squared_over_K_plus_one_vanishes": True,
            "total_gap_tends_zero_iff_prefix_sum_vanishes_and_every_scaled_square_vanishes": True,
            "time_relative_recovery_condition":
                "under own c/T_{a,k}->0, iff every k->infinity",
            "value_relative_recovery_condition":
                "under own c/G_a(T_{a,k})->0, iff every r/(K+1)->0",
            "fixed_cutoff_time_relative_obstruction": "h_a/T_{a,K}->q_{a,k} for fixed k",
            "linear_lag_per_component_value_limit":
                "L_a(x)=((1-x)^-a-1-a*x)/(a+1), 0<x<1",
            "adaptive_own_time_bound": "a*2^(a+1)/n^(a+1)",
            "adaptive_own_value_bound": "1/n",
            "latest_common_time_original_adaptive_time_recovery_automatic": True,
            "latest_common_time_original_adaptive_value_recovery_automatic": False,
            "polynomial_cost_adaptive_value_counterexample": "k_1=n,c_1=0; k_2=n+n^2,c_2=n",
            "finite_stage_list_called_limit_proof": False,
        },
        "breakpoint_certificates": breakpoints,
        "finite_general_algebraic_tail_census": census,
        "adaptive_cutoff_certificates": adaptive,
        "asymptotic_recovery_certificates": asymptotic,
        "external_examples": examples,
        "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round087_target": False,
            "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "ordinary_analysis_proves_limits": False,
            "finite_target_audit_separately_named": True,
            "asymptotic_sequences_separately_named": True,
            "sharp_phase_audit_separately_named": True,
            "main_direct_candidate_evaluation_not_independent_normalized_kernel_evaluation": True,
            "independent_iteration_is_not_main_algorithm": True,
            "finite_samples_used_as_general_limit_proof": False,
        },
        "boundaries": {
            "round066_formal_objects_created": False,
            "previous_witnesses_modified": False,
            "round086_square_theorem_merely_renamed": False,
            "arbitrary_real_exponent_covered": False,
            "arbitrary_summable_tail_classified": False,
            "heterogeneous_orders_share_one_optimal_common_time_claimed": False,
            "round079_nonmarked_model_called_second_tail_family": False,
            "round085_geometric_recovery_theorem_merely_repeated": False,
            "independent_time_series_automatically_synchronized": False,
            "bounded_lag_called_necessary": False,
            "unbounded_lag_called_incompatible_with_zero_absolute_error": False,
            "adaptive_cutoff_called_automatic_value_transport": False,
            "time_recovery_called_value_recovery": False,
            "zero_absolute_limit_called_eventual_exactness": False,
            "finite_stage_list_called_limit_proof": False,
            "round080_gateway_modified": False,
            "round078_composition_module_modified": False,
            "round085_stale_cutoff_module_modified": False,
            "round086_algebraic_tail_module_modified": False,
            "next_round_authorized": False,
            "remote_upload_performed": False,
            "package_created": False,
        },
        "violation_count": 0,
    }


def audit_payload(audit):
    census = audit["finite_general_algebraic_tail_census"]
    asymptotic = audit["asymptotic_recovery_certificates"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 87, "claims": CLAIM_IDS,
        "status": audit["status"],
        "query_count": census["counts"]["query_count"],
        "component_record_count": census["counts"]["component_record_count"],
        "kernel_identity_check_count": census["counts"]["kernel_identity_check_count"],
        "kernel_lower_bound_check_count": census["counts"]["kernel_lower_bound_check_count"],
        "kernel_upper_bound_check_count": census["counts"]["kernel_upper_bound_check_count"],
        "ratio_check_count": census["counts"]["ratio_check_count"],
        "permutation_invariance_check_count": census["counts"]["permutation_invariance_check_count"],
        "absolute_member": census["counts"]["absolute_member"],
        "absolute_nonmember": census["counts"]["absolute_nonmember"],
        "exact_yes": census["counts"]["exact_yes"], "exact_no": census["counts"]["exact_no"],
        "census_rows_sha256": census["rows_sha256"],
        "breakpoint_count": audit["breakpoint_certificates"]["breakpoint_count"],
        "adaptive_row_count": audit["adaptive_cutoff_certificates"]["row_count"],
        "analytic_family_order_row_count": asymptotic["family_order_row_count"],
        "sharp_phase_row_count": asymptotic["sharp_linear_phase_certificates"]["row_count"],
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
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 87)
    require(saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    require(saved["direct_previous_round"] == 86)
    require(saved["previous_round"]["witness_sha256"] == PREVIOUS_WITNESS_SHA256)
    require(saved["violation_count"] == 0)
    require(saved["finite_general_algebraic_tail_census"]["violation_count"] == 0)
    require(saved["asymptotic_recovery_certificates"]["family_count_per_order"] == 9)
    require(saved["asymptotic_recovery_certificates"]["family_order_row_count"] == 36)
    require(not saved["construction"]["reads_saved_round087_target"])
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
