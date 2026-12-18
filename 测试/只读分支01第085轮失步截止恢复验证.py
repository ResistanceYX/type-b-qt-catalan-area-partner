"""Read-only independent verifier for branch 01, round 085."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-stale-cutoff-recovery.json"
INPUT_SCHEMA = "typeb.branch01.stale-cutoff-recovery-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.stale-cutoff-recovery.result.v1"
AUDIT_SCHEMA = "typeb.branch01.stale-cutoff-recovery.audit.v1"
CLAIM_IDS = ["B01-T210", "B01-T211"]
PREVIOUS_WITNESS_SHA256 = "f0a64d4810d51cf894305e5310efd090ff098ce356574142a4849decf723c622"
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))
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


def invpow2(exponent):
    return Fraction(1, 2 ** exponent)


def geometric_ray(exponent):
    return exponent + 1 + invpow2(exponent)


def normalize_query(query):
    fields = {"schema", "components", "level", "stages"}
    require(type(query) is dict and set(query) == fields, "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    require(type(query["components"]) is list and query["components"], "components")
    require(all(type(identifier) is str and bool(identifier)
                for identifier in query["components"]), "component ids")
    components = sorted(query["components"])
    require(len(set(components)) == len(components), "component ids must be unique")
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
    return {"schema": INPUT_SCHEMA, "components": components,
            "level": str(level), "stages": stages}


def record_values(record, common):
    """Recompute through the lag kernel, then cross-check the affine candidate."""
    cost = Fraction(record["prefix_cost"])
    independent = record["independent_cutoff"]
    lag = common - independent
    q = invpow2(independent)
    common_q = invpow2(common)
    own_ray = geometric_ray(independent)
    common_ray = geometric_ray(common)
    polynomial = 2 ** lag - 1 - lag
    geometric = q - common_q
    overhead = polynomial + geometric
    common_gap = cost + overhead
    direct = cost + independent + q + 2 ** common * q - common_ray
    own_gap = cost + independent + q + 2 ** independent * q - own_ray
    require(own_gap == cost and direct == common_gap)
    require(polynomial >= 0 and geometric >= 0 and overhead >= 0)
    return {
        "component": record["component"],
        "prefix_cost": str(cost),
        "independent_cutoff": independent,
        "common_cutoff": common,
        "lag": lag,
        "own_time": str(2 ** independent),
        "own_optimal_ray": str(own_ray),
        "own_gap": str(cost),
        "own_time_relative": str(cost / 2 ** independent),
        "own_value_relative": str(cost / own_ray),
        "common_optimal_ray_per_component": str(common_ray),
        "stale_polynomial_part": str(polynomial),
        "stale_geometric_part": str(geometric),
        "stale_overhead": str(overhead),
        "common_gap": str(common_gap),
        "common_time_relative": str(common_gap / 2 ** common),
        "common_value_relative_per_component": str(common_gap / common_ray),
        "resynchronized": lag == 0,
    }


def analyze_stage(stage, level, index):
    common = stage["common_cutoff"]
    records = [record_values(record, common) for record in stage["records"]]
    count = len(records)
    prefix = sum((Fraction(row["prefix_cost"]) for row in reversed(records)), Fraction(0))
    overhead = sum((Fraction(row["stale_overhead"]) for row in reversed(records)), Fraction(0))
    gap = sum((Fraction(row["common_gap"]) for row in reversed(records)), Fraction(0))
    require(gap == prefix + overhead)
    ray = count * geometric_ray(common)
    time = 2 ** common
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
    level = Fraction(normalized["level"])
    stages = [analyze_stage(stage, level, index)
              for index, stage in enumerate(normalized["stages"], 1)]
    counts = {
        "stage_count": len(stages),
        "component_record_count": sum(stage["component_count"] for stage in stages),
        "absolute_member": sum(stage["stage_absolute_level"] == "member" for stage in stages),
        "absolute_nonmember": sum(stage["stage_absolute_level"] == "nonmember" for stage in stages),
        "exact_yes": sum(stage["exact_optimal"] == "yes" for stage in stages),
        "exact_no": sum(stage["exact_optimal"] == "no" for stage in stages),
        "resynchronized_stage_count": sum(stage["all_resynchronized"] for stage in stages),
        "stale_stage_count": sum(not stage["all_resynchronized"] for stage in stages),
    }
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "semantics": "old marked-edge geometric-tail candidates evaluated at one later dyadic common time",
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


def make_query(stages=None, level=0, components=("a", "b")):
    return {"schema": INPUT_SCHEMA, "components": list(components),
            "level": str(level), "stages": list(stages or [])}


def two_component_query(independent, common, cost=0, level=0):
    return make_query([stage(common, [("a", cost, independent), ("b", 0, common)])], level)


def sample_query():
    return make_query([
        stage(3, [("a", "1/2", 2), ("b", 0, 3)]),
        stage(4, [("b", "1/4", 4), ("a", 0, 1)]),
    ], level=1)


def finite_stale_cutoff_census():
    """Named finite audit; it is not used to manufacture the general formulas."""
    keys = (
        "query_count", "stage_count", "component_record_count",
        "own_gap_identity_check_count", "kernel_identity_check_count",
        "nonnegative_overhead_check_count", "zero_overhead_iff_synchronized_check_count",
        "composite_gap_check_count", "ratio_check_count", "absolute_answer_check_count",
        "exact_answer_check_count", "relative_envelope_check_count",
        "zero_absolute_lag_check_count", "permutation_invariance_check_count",
        "absolute_member", "absolute_nonmember", "exact_yes", "exact_no",
        "resynchronized_stage_count", "stale_stage_count",
    )
    counts = dict.fromkeys(keys, 0)
    rows = []
    for left_k, right_k in itertools.product((2, 1, 0), repeat=2):
        for common in range(max(left_k, right_k) + 4, max(left_k, right_k) - 1, -1):
            for left_cost, right_cost in itertools.product(tuple(reversed(COSTS)), repeat=2):
                base = make_query([stage(common, [("a", left_cost, left_k),
                                                  ("b", right_cost, right_k)])])
                for level in reversed(LEVELS):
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
                        q = invpow2(independent)
                        common_q = invpow2(common)
                        own = cost + independent + q + 2 ** independent * q - geometric_ray(independent)
                        require(own == cost)
                        counts["own_gap_identity_check_count"] += 1
                        direct = cost + independent + q + 2 ** common * q - geometric_ray(common)
                        kernel = cost + (2 ** lag - 1 - lag) + q - common_q
                        require(direct == kernel == Fraction(row["common_gap"]))
                        direct_values.append(direct)
                        kernel_values.append(kernel)
                        counts["kernel_identity_check_count"] += 1
                        overhead = Fraction(row["stale_overhead"])
                        require(overhead >= 0 and (overhead == 0) == (lag == 0))
                        counts["nonnegative_overhead_check_count"] += 1
                        counts["zero_overhead_iff_synchronized_check_count"] += 1
                        require(Fraction(row["own_time_relative"]) == cost / 2 ** independent)
                        require(Fraction(row["own_value_relative"]) == cost / geometric_ray(independent))
                        require(Fraction(row["common_time_relative"]) == direct / 2 ** common)
                        require(Fraction(row["common_value_relative_per_component"]) ==
                                direct / geometric_ray(common))
                        counts["ratio_check_count"] += 4
                        require(overhead / 2 ** common <= 2 * q)
                        counts["relative_envelope_check_count"] += 1
                        if lag >= 3:
                            require(overhead / 2 ** common >= q / 2)
                            require(overhead >= 2 ** (lag - 1))
                            counts["relative_envelope_check_count"] += 2
                        require(overhead <= 2 ** lag + 1)
                        counts["relative_envelope_check_count"] += 1
                        if lag <= 1:
                            require(overhead == (invpow2(common) if lag == 1 else 0))
                        else:
                            require(overhead >= 1)
                        counts["zero_absolute_lag_check_count"] += 1
                    total = sum(direct_values, Fraction(0))
                    require(total == sum(kernel_values, Fraction(0)) ==
                            Fraction(current["total_gap"]))
                    require(Fraction(current["total_prefix_cost"]) +
                            Fraction(current["total_stale_overhead"]) == total)
                    counts["composite_gap_check_count"] += 2
                    require(Fraction(current["time_relative"]) == total / 2 ** common)
                    require(Fraction(current["value_relative"]) ==
                            total / (2 * geometric_ray(common)))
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
                                          level, ("b", "a"))
                    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(result))
                    counts["permutation_invariance_check_count"] += 1
                    rows.append({
                        "left_cutoff": left_k, "right_cutoff": right_k,
                        "common_cutoff": common,
                        "left_cost": str(left_cost), "right_cost": str(right_cost),
                        "level": str(level),
                        "lags": [row["lag"] for row in current["records"]],
                        "prefix": current["total_prefix_cost"],
                        "overhead": current["total_stale_overhead"],
                        "gap": current["total_gap"],
                        "time_relative": current["time_relative"],
                        "value_relative": current["value_relative"],
                        "absolute": current["stage_absolute_level"],
                        "exact": current["exact_optimal"],
                    })
    cost_order = {str(value): index for index, value in enumerate(COSTS)}
    level_order = {str(value): index for index, value in enumerate(LEVELS)}
    rows.sort(key=lambda row: (row["left_cutoff"], row["right_cutoff"], row["common_cutoff"],
                               cost_order[row["left_cost"]], cost_order[row["right_cost"]],
                               level_order[row["level"]]))
    require(counts["query_count"] == len(rows))
    return {
        "counts": counts,
        "rows": rows,
        "rows_sha256": sha256(canonical_bytes(rows)),
        "independent_cutoff_grid": [0, 1, 2],
        "extra_common_lags": [0, 1, 2, 3, 4],
        "cost_options": [str(value) for value in COSTS],
        "levels": [str(value) for value in LEVELS],
        "ordinary_analysis_enumerates_sequences_or_limits": False,
        "finite_grid_replaces_general_proof": False,
        "violation_count": 0,
    }


def family_row(name, parameter, independent, common, cost=0):
    result = analyze_target(two_component_query(independent, common, cost))
    current = result["stages"][0]
    first = current["records"][0]
    return {
        "name": name, "parameter": str(parameter),
        "independent_cutoff": independent, "common_cutoff": common,
        "lag": first["lag"], "gap": current["total_gap"],
        "time_relative": current["time_relative"],
        "value_relative": current["value_relative"],
        "exact": current["exact_optimal"],
    }


def asymptotic_recovery_certificates():
    """Analytic sequences; finite rows illustrate but never prove the stated limits."""
    specifications = [
        ("synchronized", list(range(1, 9)), lambda n: (n, n),
         "k=K=n", "0", "0", "0", "0", True, True),
        ("unit_lag_absolute_zero_not_exact", list(range(1, 9)), lambda n: (n - 1, n),
         "k=n-1, K=n", "2^-n", "0", "0", "0", False, True),
        ("fixed_lag_two_positive_absolute_limit", list(range(1, 9)), lambda n: (n, n + 2),
         "k=n, K=n+2", "1+2^-n-2^-(n+2)", "1", "0", "0", False, True),
        ("linear_lag_time_without_value", list(range(1, 9)), lambda n: (n, 2 * n),
         "k=n, K=2n", "2^n-1-n+2^-n-2^-2n", "infinity", "0", "infinity", False, False),
        ("unbounded_log_lag_value_recovery", list(range(1, 7)), lambda m: (4 ** m - m, 4 ** m),
         "K=4^m, k=K-m", "2^m-1-m+2^-(4^m-m)-2^-4^m", "infinity", "0", "0", False, False),
        ("fixed_cutoff_time_failure", list(range(1, 9)), lambda n: (0, n),
         "k=0, K=n", "2^n-n-2^-n", "infinity", "1", "infinity", False, False),
        ("vanishing_prefix_cost_synchronized", list(range(1, 9)), lambda n: (n, n),
         "k=K=n", "1/n", "0", "0", "0", False, True),
    ]
    families = []
    for (name, parameters, rule, cutoff_rule, gap_formula, gap_limit,
         time_limit, value_limit, eventually_exact, bounded_lag) in specifications:
        rows = []
        for parameter in parameters:
            independent, common = rule(parameter)
            cost = Fraction(1, parameter) if name == "vanishing_prefix_cost_synchronized" else Fraction(0)
            row = family_row(name, parameter, independent, common, cost)
            gap = Fraction(row["gap"])
            if name == "synchronized":
                require(gap == 0 and row["exact"] == "yes")
            elif name == "unit_lag_absolute_zero_not_exact":
                require(gap == invpow2(parameter) and row["exact"] == "no")
            elif name == "fixed_lag_two_positive_absolute_limit":
                require(gap == 1 + invpow2(parameter) - invpow2(parameter + 2) and gap > 1)
            elif name == "linear_lag_time_without_value":
                require(gap == 2 ** parameter - 1 - parameter +
                        invpow2(parameter) - invpow2(2 * parameter))
            elif name == "unbounded_log_lag_value_recovery":
                require(row["lag"] == parameter)
                require(Fraction(2 ** row["lag"], row["common_cutoff"]) == invpow2(parameter))
                require(gap == 2 ** parameter - 1 - parameter +
                        invpow2(4 ** parameter - parameter) - invpow2(4 ** parameter))
            elif name == "fixed_cutoff_time_failure":
                require(gap == 2 ** parameter - parameter - invpow2(parameter))
                require(Fraction(row["time_relative"]) ==
                        1 - (parameter + invpow2(parameter)) / 2 ** parameter)
            elif name == "vanishing_prefix_cost_synchronized":
                require(gap == Fraction(1, parameter) and row["exact"] == "no")
            rows.append(row)
        families.append({
            "name": name, "cutoff_rule": cutoff_rule,
            "prefix_cost_rule": "1/n" if name == "vanishing_prefix_cost_synchronized" else "0",
            "gap_formula": gap_formula, "gap_limit": gap_limit,
            "time_relative_limit": time_limit, "value_relative_limit": value_limit,
            "eventually_exact": eventually_exact, "bounded_lag": bounded_lag,
            "rows": rows,
        })
    by_name = {row["name"]: row for row in families}
    require(by_name["unbounded_log_lag_value_recovery"]["value_relative_limit"] == "0")
    require(not by_name["unbounded_log_lag_value_recovery"]["bounded_lag"])
    require(by_name["linear_lag_time_without_value"]["time_relative_limit"] == "0")
    require(by_name["linear_lag_time_without_value"]["value_relative_limit"] == "infinity")
    return {
        "families": families,
        "family_count": len(families),
        "time_recovery_iff_all_independent_cutoffs_diverge_under_local_time_certificates": True,
        "value_recovery_iff_two_to_lag_over_common_cutoff_vanishes_under_local_value_certificates": True,
        "latest_common_time_makes_original_adaptive_time_transport_automatic": True,
        "bounded_lag_is_sufficient_but_not_necessary_for_value_recovery": True,
        "value_recovery_implies_time_recovery_in_this_geometric_model": True,
        "converse_implications_claimed": False,
        "finite_rows_replace_general_limit_proof": False,
        "violation_count": 0,
    }


def external_examples():
    specifications = [
        ("resynchronized_exact", two_component_query(3, 3, 0, 0)),
        ("positive_prefix_despite_sync", two_component_query(3, 3, "1/2", "1/2")),
        ("unit_lag", two_component_query(3, 4, 0, 0)),
        ("fixed_lag_two", two_component_query(3, 5, 0, 1)),
        ("linear_lag", two_component_query(3, 6, 0, 0)),
        ("unbounded_log_lag_sample", two_component_query(61, 64, 0, 4)),
        ("fixed_cutoff", two_component_query(0, 4, 0, 0)),
        ("three_components", make_query([stage(5, [
            ("c", "1/4", 5), ("a", 0, 3), ("b", "1/2", 4)])], 2, ("c", "a", "b"))),
        ("multiple_stages", sample_query()),
        ("empty_stages", make_query([], 0)),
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
        elif name == "unit_lag":
            require(result["stages"][0]["total_stale_overhead"] == "1/16")
        elif name == "fixed_lag_two":
            require(result["stages"][0]["total_gap"] == "35/32" and
                    result["stages"][0]["stage_absolute_level"] == "nonmember")
        elif name == "linear_lag":
            require(result["stages"][0]["total_gap"] == "263/64")
        elif name == "unbounded_log_lag_sample":
            require(result["stages"][0]["records"][0]["lag"] == 3)
            require(Fraction(result["stages"][0]["total_gap"]) > 4)
        elif name == "fixed_cutoff":
            require(result["stages"][0]["total_gap"] == "191/16")
        elif name == "three_components":
            require(result["stages"][0]["component_count"] == 3 and
                    [row["component"] for row in result["stages"][0]["records"]] == ["a", "b", "c"])
        elif name == "multiple_stages":
            require(result["counts"]["stage_count"] == 2)
        elif name == "empty_stages":
            require(result["stages"] == [] and result["counts"]["stage_count"] == 0)
        rows.append({"name": name, "query": query, "stages": result["stages"],
                     "counts": result["counts"]})
    canonical = analyze_target(specifications[8][1])
    shuffled = json.loads(canonical_bytes(specifications[8][1]))
    shuffled["components"].reverse()
    for current in shuffled["stages"]:
        current["records"].reverse()
    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(canonical))
    return {
        "rows": rows, "row_count": len(rows),
        "rows_sha256": sha256(canonical_bytes(rows)),
        "component_and_record_order_permutation_invariant": True,
        "stage_order_is_semantic": True,
        "empty_stages_prove_no_limit": True,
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
        if not path:
            query["extra"] = 0
        else:
            target = query
            for key in path:
                target = target[key]
            target["extra"] = 0
        invalid.append(query)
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
        raw.replace(b'"prefix_cost":"1/2"', b'"prefix_cost":"1/2","prefix_cost":"1/2"', 1),
        raw.replace(b'"level":"1"', b'"level":1.0'),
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
    census = finite_stale_cutoff_census()
    asymptotic = asymptotic_recovery_certificates()
    examples = external_examples()
    invalid = invalid_input_audit()
    require(census["violation_count"] == asymptotic["violation_count"] ==
            invalid["violation_count"] == 0)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 85,
        "title": "失步独立截止的可恢复条件",
        "direct_previous_round": 84,
        "claims": CLAIM_IDS,
        "status": "PASS",
        "previous_round": {
            "round": 84, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round085_start": "FINAL_READONLY_SEAL_OK",
        },
        "mathematical_model": {
            "finite_components": True,
            "common_integer_cutoff_at_least_every_independent_cutoff": True,
            "common_time": "T=2^K",
            "geometric_ray_per_component": "G(2^k)=k+1+2^-k",
            "old_candidate_base": "c+k+2^-k",
            "old_candidate_direction": "2^-k",
            "own_gap": "c",
            "stale_kernel": "h(k,K)=2^(K-k)-1-(K-k)+2^-k-2^-K",
            "total_gap": "sum(c_alpha)+sum(h(k_alpha,K))",
            "arithmetic_records_do_not_prove_topological_convergence": True,
        },
        "exact_recovery_laws": {
            "overhead_nonnegative": True,
            "overhead_zero_iff_lag_zero": True,
            "stage_gap_zero_iff_zero_prefix_costs_and_zero_lags": True,
            "stale_overhead_tends_zero_iff_lag_eventually_at_most_one_when_K_diverges": True,
            "total_gap_tends_zero_iff_prefix_sum_tends_zero_and_all_lags_eventually_at_most_one": True,
            "time_relative_recovery_condition": "under own c/2^k -> 0, iff every k -> infinity",
            "value_relative_recovery_condition": "under own c/G(2^k) -> 0, iff every 2^(K-k)/K -> 0",
            "bounded_lag_sufficient_not_necessary": True,
            "latest_common_time_original_adaptive_time_recovery_automatic": True,
            "finite_stage_list_called_limit_proof": False,
        },
        "finite_stale_cutoff_census": census,
        "asymptotic_recovery_certificates": asymptotic,
        "external_examples": examples,
        "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round085_target": False,
            "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "ordinary_analysis_proves_limits": False,
            "finite_target_audit_separately_named": True,
            "asymptotic_sequences_separately_named": True,
            "main_direct_candidate_evaluation_not_independent_kernel_evaluation": True,
            "independent_iteration_is_not_main_algorithm": True,
            "finite_samples_used_as_general_limit_proof": False,
        },
        "boundaries": {
            "round066_formal_objects_created": False,
            "previous_witnesses_modified": False,
            "round078_counterexample_merely_repeated": False,
            "round084_common_time_theorem_merely_repeated": False,
            "independent_time_series_automatically_synchronized": False,
            "bounded_lag_called_necessary": False,
            "time_recovery_called_value_recovery": False,
            "zero_absolute_limit_called_eventual_exactness": False,
            "finite_stage_list_called_limit_proof": False,
            "round080_gateway_modified": False,
            "round078_composition_module_modified": False,
            "round084_finite_composite_module_modified": False,
            "next_round_authorized": False,
            "remote_upload_performed": False,
            "package_created": False,
        },
        "violation_count": 0,
    }


def audit_payload(audit):
    census = audit["finite_stale_cutoff_census"]
    asymptotic = audit["asymptotic_recovery_certificates"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 85,
        "claims": CLAIM_IDS,
        "status": audit["status"],
        "query_count": census["counts"]["query_count"],
        "component_record_count": census["counts"]["component_record_count"],
        "kernel_identity_check_count": census["counts"]["kernel_identity_check_count"],
        "ratio_check_count": census["counts"]["ratio_check_count"],
        "relative_envelope_check_count": census["counts"]["relative_envelope_check_count"],
        "zero_absolute_lag_check_count": census["counts"]["zero_absolute_lag_check_count"],
        "permutation_invariance_check_count": census["counts"]["permutation_invariance_check_count"],
        "absolute_member": census["counts"]["absolute_member"],
        "absolute_nonmember": census["counts"]["absolute_nonmember"],
        "exact_yes": census["counts"]["exact_yes"],
        "exact_no": census["counts"]["exact_no"],
        "census_rows_sha256": census["rows_sha256"],
        "analytic_family_count": asymptotic["family_count"],
        "external_example_count": audit["external_examples"]["row_count"],
        "invalid_input_count": audit["invalid_input_audit"]["invalid_input_count"],
        "violation_count": audit["violation_count"],
        "construction_reads_saved_target": False,
        "solver_used": False,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": path_label(WITNESS),
        "witness_bytes": len(raw),
        "witness_sha256": sha256(raw),
    }


def read_witness(path=None):
    path = WITNESS if path is None else Path(path)
    raw = path.read_bytes()
    saved = parse_json(raw)
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 85)
    require(saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    require(saved["direct_previous_round"] == 84)
    require(saved["previous_round"]["witness_sha256"] == PREVIOUS_WITNESS_SHA256)
    require(saved["violation_count"] == 0)
    require(saved["finite_stale_cutoff_census"]["violation_count"] == 0)
    require(saved["asymptotic_recovery_certificates"]["family_count"] == 7)
    require(not saved["construction"]["reads_saved_round085_target"])
    require(not saved["construction"]["solver_used"])
    require(not saved["boundaries"]["next_round_authorized"])
    require(canonical_bytes(saved) == canonical_bytes(build_audit()),
            "witness differs from fresh audit")
    return audit_payload(saved)


def replay_saved(saved):
    verify_witness(saved)
    return audit_payload(saved)


def build(query):
    return analyze_target(query)


def build_bytes(raw):
    return analyze_input_bytes(raw)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--analyze", type=Path)
    parser.add_argument("--stdin", action="store_true")
    args = parser.parse_args(argv)
    require(not (args.analyze and args.stdin), "choose one external input")
    require(sum(bool(value) for value in (args.verify, args.replay_read_only,
                args.analyze is not None, args.stdin)) <= 1, "choose at most one operation")
    if args.verify or args.replay_read_only:
        saved = read_witness(args.witness)
        report = replay_saved(saved) if args.replay_read_only else verify_witness(saved)
        print(canonical_bytes(report).decode("utf-8"))
    elif args.analyze is not None or args.stdin:
        use_stdin = args.stdin or str(args.analyze) == "-"
        raw = sys.stdin.buffer.read() if use_stdin else args.analyze.read_bytes()
        print(canonical_bytes(analyze_input_bytes(raw)).decode("utf-8"))
    else:
        print(canonical_bytes(audit_payload(build_audit())).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
