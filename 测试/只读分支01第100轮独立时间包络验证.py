"""Branch 01, round 100: independent-time envelopes and zero-cost time donation."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import itertools
import json
from pathlib import Path
import sys

def _load_previous():
    import importlib.util
    path = Path(__file__).resolve().parents[1] / "测试/只读分支01第099轮恢复上极限实现纤维验证.py"
    spec = importlib.util.spec_from_file_location("round100_independent_previous099", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


previous = _load_previous()
joint = previous.base
base = joint.base
triples = previous.triples
ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-independent-time-envelope.json"
INPUT_SCHEMA = "typeb.branch01.independent-time-envelope-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.independent-time-envelope.result.v1"
AUDIT_SCHEMA = "typeb.branch01.independent-time-envelope.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T240", "B01-T241"]
PREVIOUS_WITNESS_SHA256 = "6a2eece172e7f663aca764c488247161f00dd2540f2a2a2be888db249e2a3dc1"
ORDERS = (1, 2, 3, 5)
ORDER_PAIRS = ((1, 1), (1, 2), (2, 1), (2, 3))
TIME_PAIRS = ((0, 0), (0, 1), (1, 0), (Fraction(1, 10), 2), (19, 19))
COST_PAIRS = ((0, 0), (Fraction(1, 2), Fraction(1, 4)), (1, 0), (0, 1))

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def nonnegative(value, label):
    answer = base.exact_rational(value, label)
    require(answer >= 0, label)
    return answer


def order_value(value):
    require(type(value) is int and value >= 1, "order must be a positive integer")
    return value


def stage(records):
    return {"records": [{"component": component, "time": str(Fraction(time)),
                         "prefix_cost": str(Fraction(cost))} for component, time, cost in records]}


def make_query(stages=None, components=(("a", 1), ("b", 2)), level="1"):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": component, "order": order} for component, order in components],
            "level": str(Fraction(level)), "stages": [] if stages is None else stages}


def sample_query():
    return make_query([
        stage([("a", 0, 0), ("b", 0, 0)]),
        stage([("a", 0, "1/2"), ("b", 19, "1/4")]),
        stage([("b", 19, "1/4"), ("a", 19, "1/2")]),
        stage([("a", 0, 1), ("b", 100, 0)]),
    ])


def donor_query(n=5, costed_order=1, donor_order=2, extra_orders=()):
    require(type(n) is int and n >= 1, "donor index")
    components = [("costed", costed_order), ("donor", donor_order)]
    components += [(f"idle_{index}", order) for index, order in enumerate(extra_orders)]
    records = [("costed", 0, 1), ("donor", n, 0)]
    records += [(f"idle_{index}", 0, 0) for index in range(len(extra_orders))]
    return make_query([stage(records)], components=components)


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = {}
    for row in query["components"]:
        strict_object(row, {"component", "order"}, "component row")
        component = row["component"]
        require(type(component) is str and component and component not in components, "component")
        components[component] = order_value(row["order"])
    level = nonnegative(query["level"], "level")
    require(type(query["stages"]) is list, "stages")
    stages = []
    for raw_stage in query["stages"]:
        strict_object(raw_stage, {"records"}, "independent-time stage")
        require(type(raw_stage["records"]) is list, "records")
        require(len(raw_stage["records"]) == len(components), "record coverage")
        records = {}
        for row in raw_stage["records"]:
            strict_object(row, {"component", "time", "prefix_cost"}, "independent-time record")
            component = row["component"]
            require(type(component) is str and component in components and component not in records,
                    "record component")
            records[component] = (nonnegative(row["time"], "component time"),
                                  nonnegative(row["prefix_cost"], "prefix cost"))
        require(set(records) == set(components), "record coverage")
        stages.append(records)
    return dict(sorted(components.items())), level, stages


def optimal_ray(order, time):
    """Independent route: reverse-inequality bisection and direct neighboring-line minimization."""
    require(type(time) is Fraction and time >= 0, "independent component time")
    if time <= base.tail_time(order, 0):
        cutoff = 0
    else:
        low, high = 0, 1
        while base.tail_time(order, high) < time:
            low, high = high, 2 * high
        while high - low > 1:
            middle = (low + high) // 2
            if base.tail_time(order, middle) >= time:
                high = middle
            else:
                low = middle
        cutoff = high
    ray = base.affine_line(order, cutoff, time)
    for candidate in range(max(0, cutoff - 3), cutoff + 6):
        require(ray <= base.affine_line(order, candidate, time), "independent neighboring minimum")
    minimizers = [cutoff, cutoff + 1] if time == base.tail_time(order, cutoff) else [cutoff]
    require(all(base.affine_line(order, item, time) == ray for item in minimizers),
            "independent minimizer rays")
    return ray, minimizers

def local_time_relative(cost, time):
    if cost == 0:
        return Fraction(0), "zero_gap"
    if time == 0:
        return "infinity", "infinite_zero_time_positive_gap"
    return cost / time, "finite"


def sum_extended(values):
    if any(value == "infinity" for value in values):
        return "infinity"
    return sum(values, Fraction(0))


def analyze_normalized_stage(components, level, records, stage_index):
    analyzed = []
    local_times = []
    for component in sorted(components, reverse=True):
        order = components[component]
        time, cost = records[component]
        ray, minimizers = optimal_ray(order, time)
        local, local_status = local_time_relative(cost, time)
        local_times.append(local)
        analyzed.append({"component": component, "order": order, "time": str(time),
                         "prefix_cost": str(cost), "optimal_cutoffs": minimizers,
                         "optimal_ray": str(ray), "local_time_relative": str(local),
                         "local_time_relative_status": local_status,
                         "reoptimized_extra_gap": "0", "reoptimized_gap": str(cost)})
    gap = sum((records[name][1] for name in sorted(components, reverse=True)), Fraction(0))
    ray = sum((Fraction(row["optimal_ray"]) for row in analyzed), Fraction(0))
    require(ray >= len(components), "each algebraic optimal ray is at least one")
    value_relative = gap / ray
    lowest = min(components.values())
    exponent = lowest + 1
    value_power = value_relative ** exponent
    time_relative = sum_extended(local_times)
    times = [records[name][0] for name in sorted(components)]
    common = times[0] if all(time == times[0] for time in times) else None
    legacy_modulus = None if common is None else gap ** exponent / (1 + common)
    common_bounds = None
    if common is not None:
        common_bounds = base.aggregate_power_bounds(list(components.values()), common)
        lower = legacy_modulus / common_bounds["upper_coefficient_power"]
        upper = legacy_modulus / common_bounds["lower_coefficient_power"]
        require(lower <= value_power <= upper, "common-time value comparison")
        common_bounds = {"powered_ray_lower_bound": str(common_bounds["powered_ray_lower_bound"]),
                         "powered_ray_upper_bound": str(common_bounds["powered_ray_upper_bound"]),
                         "powered_value_relative_lower_bound": str(lower),
                         "powered_value_relative_upper_bound": str(upper)}
    time_status = ("infinite" if time_relative == "infinity" else
                   "zero" if time_relative == 0 else "finite_positive")
    analyzed.sort(key=lambda row: row["component"])
    return {"stage_index": stage_index, "time_regime": "common" if common is not None else "independent",
            "common_time": None if common is None else str(common),
            "component_count": len(components), "lowest_order": lowest,
            "growth_power_denominator": exponent, "records": analyzed,
            "total_gap": str(gap), "composite_optimal_ray": str(ray),
            "time_relative": str(time_relative), "time_relative_status": time_status,
            "value_relative": str(value_relative), "value_relative_power": str(value_power),
            "legacy_common_time_recovery_modulus": None if legacy_modulus is None else str(legacy_modulus),
            "common_time_comparison": common_bounds,
            "zero_time_positive_cost_components": sorted(name for name in components
                    if records[name][0] == 0 and records[name][1] > 0),
            "zero_cost_positive_time_components": sorted(name for name in components
                    if records[name][1] == 0 and records[name][0] > 0),
            "stage_absolute_level": "member" if gap <= level else "nonmember",
            "exact_optimal": "yes" if gap == 0 else "no", "finite_stage_limit_claimed": False}


def analyze_target(query):
    components, level, stages = normalize_query(query)
    result_stages = [analyze_normalized_stage(components, level, records, index)
                     for index, records in enumerate(stages)]
    counts = {"stage_count": len(stages),
              "record_count": len(stages) * len(components),
              "common_time_stage_count": sum(row["time_regime"] == "common" for row in result_stages),
              "independent_time_stage_count": sum(row["time_regime"] == "independent" for row in result_stages),
              "zero_gap_stage_count": sum(row["total_gap"] == "0" for row in result_stages),
              "infinite_time_relative_stage_count": sum(row["time_relative"] == "infinity" for row in result_stages),
              "zero_cost_positive_time_record_count": sum(len(row["zero_cost_positive_time_components"])
                                                           for row in result_stages),
              "ambiguous_optimal_cutoff_record_count": sum(sum(len(record["optimal_cutoffs"]) == 2
                                                                for record in row["records"])
                                                            for row in result_stages),
              "exact_optimal_yes_count": sum(row["exact_optimal"] == "yes" for row in result_stages),
              "exact_optimal_no_count": sum(row["exact_optimal"] == "no" for row in result_stages)}
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "lowest_order": min(components.values()), "growth_power_denominator": min(components.values()) + 1,
            "counts": counts, "stages": result_stages,
            "definitions": {"C": "sum of component prefix costs after reoptimization at each component's own time",
                            "F": "sum of G_order(component time)",
                            "V": "C/F", "generalized_value_power": "(C/F)^(minimum order + 1)",
                            "T": "sum of extended local c/time; zero cost gives zero even at zero time"},
            "time_relative_convention": "sum over components: 0 if c=0; c/t if c>0,t>0; infinity if c>0,t=0",
            "value_recovery_criterion": "C_n/F_n -> 0, equivalently (C_n/F_n)^(m+1) -> 0",
            "ordinary_analysis_proves_recovery_limit": False,
            "ordinary_analysis_proves_asymptotic_recovery": False,
            "finite_independent_time_rows_authorize_clock_law_inference": False,
            "old_common_time_V_to_T_with_positive_lower_gap_migrates_unconditionally": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def from_common_time_query(query):
    """Explicit lossless stage adapter; old limsup certificates are deliberately not imported."""
    require(type(query) is dict and query.get("schema") in {base.INPUT_SCHEMA, previous.INPUT_SCHEMA},
            "explicit common-time query schema")
    for key in ("components", "level", "stages"):
        require(key in query, "common-time adapter field")
    stages = []
    for old_stage in query["stages"]:
        strict_object(old_stage, {"common_time", "records"}, "old common-time stage")
        stages.append({"records": [{"component": row["component"], "time": old_stage["common_time"],
                                    "prefix_cost": row["prefix_cost"]} for row in old_stage["records"]]})
    return {"schema": INPUT_SCHEMA, "components": copy.deepcopy(query["components"]),
            "level": query["level"], "stages": stages}


def from_previous_query(query):
    require(type(query) is dict and query.get("schema") == previous.INPUT_SCHEMA, "round099 adapter")
    return from_common_time_query(query)


def to_base_query(query):
    components, level, stages = normalize_query(query)
    converted = []
    for records in stages:
        times = {records[name][0] for name in components}
        require(len(times) == 1, "only common-time stages have a legacy adapter")
        common = next(iter(times))
        converted.append(base.stage([(name, records[name][1]) for name in components], common))
    return base.make_query(converted, components=tuple(components.items()), level=level)


def parameter_fraction(value, label):
    require(type(value) in (int, str, Fraction) and type(value) is not bool, label)
    return Fraction(value)


def _affine_numbers(orders, slopes, offsets):
    require(type(orders) in (list, tuple) and orders, "affine orders")
    require(len(orders) == len(slopes) == len(offsets), "affine parameter coverage")
    orders = [order_value(order) for order in orders]
    slopes = [parameter_fraction(value, "clock slope") for value in slopes]
    offsets = [parameter_fraction(value, "clock offset") for value in offsets]
    require(all(value > 0 for value in slopes), "clock slopes must be positive")
    require(all(value >= 0 for value in offsets), "clock offsets must be nonnegative")
    return orders, slopes, offsets


def affine_clock_parameters(orders, slopes, offsets):
    orders, slopes, offsets = _affine_numbers(orders, slopes, offsets)
    lowest = min(orders)
    exponent = lowest + 1
    count = len(orders)
    lowest_count = orders.count(lowest)
    etas = [min(Fraction(1), slope) for slope in slopes]
    eta = min(value for value, order in zip(etas, orders) if order == lowest)
    upper_scale = max([Fraction(1), *slopes, *offsets])
    lower_power = Fraction(lowest_count ** exponent * lowest,
                           2 ** (lowest + 2) * (lowest + 1)) * eta
    upper_power = (16 * count * upper_scale) ** exponent
    common = all(slope == 1 and offset == 0 for slope, offset in zip(slopes, offsets))
    if common:
        old = base.aggregate_power_bounds(orders, Fraction(0))
        require(lower_power == old["lower_coefficient_power"], "common lower constant reduction")
        require(upper_power == old["upper_coefficient_power"], "common upper constant reduction")
    return {"orders": orders, "slopes": list(map(str, slopes)), "offsets": list(map(str, offsets)),
            "component_count": count, "lowest_order": lowest, "growth_power_denominator": exponent,
            "lowest_order_component_count": lowest_count,
            "per_component_eta": list(map(str, etas)), "lowest_order_eta": str(eta),
            "upper_clock_scale": str(upper_scale),
            "powered_envelope_lower_constant": str(lower_power),
            "powered_envelope_upper_constant": str(upper_power),
            "common_time_special_case": common,
            "clock_rule": "t_alpha=slopes_alpha*t+offsets_alpha",
            "powered_envelope_bounds": "L*(1+t)<=F^(m+1)<=H*(1+t)",
            "value_power_comparison": "R/H<=(C/F)^(m+1)<=R/L, R=C^(m+1)/(1+t)",
            "affine_clock_law_inferred_from_finite_stages": False}


def _affine_constants(orders, slopes, offsets):
    public = affine_clock_parameters(orders, slopes, offsets)
    return (public, Fraction(public["powered_envelope_lower_constant"]),
            Fraction(public["powered_envelope_upper_constant"]))


def affine_bound_row(orders, slopes, offsets, common_time, costs):
    orders, slopes, offsets = _affine_numbers(orders, slopes, offsets)
    public, lower_power, upper_power = _affine_constants(orders, slopes, offsets)
    common_time = nonnegative(str(common_time), "latent common time")
    require(type(costs) in (list, tuple) and len(costs) == len(orders), "affine costs")
    costs = [nonnegative(str(value), "affine cost") for value in costs]
    times = [slope * common_time + offset for slope, offset in zip(slopes, offsets)]
    rays = [optimal_ray(order, time)[0] for order, time in zip(orders, times)]
    envelope = sum(rays, Fraction(0))
    gap = sum(costs, Fraction(0))
    exponent = public["growth_power_denominator"]
    old_modulus = gap ** exponent / (1 + common_time)
    value_power = (gap / envelope) ** exponent
    lower_value = old_modulus / upper_power
    upper_value = old_modulus / lower_power
    require(lower_power * (1 + common_time) <= envelope ** exponent <= upper_power * (1 + common_time),
            "affine powered envelope bounds")
    require(lower_value <= value_power <= upper_value, "affine value-power comparison")
    local = [local_time_relative(cost, time)[0] for cost, time in zip(costs, times)]
    return {"orders": orders, "slopes": list(map(str, slopes)), "offsets": list(map(str, offsets)),
            "common_time": str(common_time), "costs": list(map(str, costs)),
            "component_times": list(map(str, times)), "component_rays": list(map(str, rays)),
            "total_gap": str(gap), "composite_optimal_ray": str(envelope),
            "time_relative": str(sum_extended(local)),
            "legacy_common_time_recovery_modulus": str(old_modulus),
            "value_relative_power": str(value_power),
            "powered_value_relative_lower_bound": str(lower_value),
            "powered_value_relative_upper_bound": str(upper_value),
            "powered_ray_lower_bound": str(lower_power * (1 + common_time)),
            "powered_ray_upper_bound": str(upper_power * (1 + common_time)),
            "finite_row_replaces_general_proof": False}


def affine_implication_row(orders, slopes, offsets, n):
    require(type(n) is int and n >= 1, "affine implication index")
    costs = [1] + [0] * (len(orders) - 1)
    row = affine_bound_row(orders, slopes, offsets, Fraction(n * n), costs)
    slope, offset = parameter_fraction(slopes[0], "slope"), parameter_fraction(offsets[0], "offset")
    require(row["total_gap"] == "1", "affine family fixed positive gap")
    require(row["legacy_common_time_recovery_modulus"] == str(Fraction(1, 1 + n * n)),
            "affine family old modulus")
    require(row["time_relative"] == str(Fraction(1, slope * n * n + offset)),
            "affine family time error")
    row["analytic_limits"] = {"absolute": "no", "value": "yes", "time": "yes",
                              "reason": "C=1; R=1/(1+n^2)->0; all positive slopes force component times to infinity"}
    return row


def donor_family_row(costed_order, donor_order, n, extra_orders=()):
    query = donor_query(n, costed_order, donor_order, extra_orders)
    result = analyze_target(query)
    row = result["stages"][0]
    components = {entry["component"]: entry["order"] for entry in query["components"]}
    donor_ray = optimal_ray(donor_order, Fraction(n))[0]
    expected_envelope = len(components) - 1 + donor_ray
    require(row["total_gap"] == "1" and row["time_relative"] == "infinity", "donor gap and time")
    require(Fraction(row["composite_optimal_ray"]) == expected_envelope, "donor envelope identity")
    require(Fraction(row["value_relative"]) == 1 / expected_envelope, "donor value identity")
    exponent = min(components.values()) + 1
    donor_power_bound = Fraction(donor_order, 2 ** (donor_order + 2) * (donor_order + 1)) * (1 + n)
    require(donor_ray ** (donor_order + 1) >= donor_power_bound, "donor ray diverges by global lower bound")
    return {"costed_order": costed_order, "donor_order": donor_order, "extra_orders": list(extra_orders),
            "n": n, "total_gap": "1", "donor_ray": str(donor_ray),
            "composite_optimal_ray": row["composite_optimal_ray"], "value_relative": row["value_relative"],
            "value_relative_power": row["value_relative_power"], "time_relative": "infinity",
            "powered_donor_ray_lower_bound": str(donor_power_bound),
            "fake_min_common_time": {"time": "0", "legacy_modulus": "1", "time_relative": "infinity",
                                     "value_recovery_predicted": False, "time_recovery_predicted": False},
            "fake_max_common_time": {"time": str(n), "legacy_modulus": str(Fraction(1, 1 + n)),
                                     "time_relative": str(Fraction(1, n)),
                                     "value_recovery_predicted": True, "time_recovery_predicted": True},
            "analytic_limits": {"absolute": "no", "value": "yes", "time": "no"},
            "old_common_time_conditional_V_to_T_survives": False,
            "zero_cost_donor_contributes_gap": False, "zero_cost_donor_contributes_envelope": True,
            "zero_cost_donor_contributes_time_error": False,
            "finite_row_replaces_general_limit_proof": False}


def bounded_gap_time_row(order, n):
    require(type(n) is int and n >= 1, "bounded-gap time index")
    query = make_query([stage([("costed", n * n, 1), ("idle", 0, 0)])],
                       components=(("costed", order), ("idle", order + 1)))
    row = analyze_target(query)["stages"][0]
    require(row["total_gap"] == "1" and row["time_relative"] == str(Fraction(1, n * n)),
            "bounded gap and vanishing time")
    ray = optimal_ray(order, Fraction(n * n))[0]
    require(Fraction(row["composite_optimal_ray"]) == 1 + ray, "bounded-gap envelope")
    row["analytic_limits"] = {"absolute": "no", "value": "yes", "time": "yes",
                              "reason": "C=1 is bounded, T=1/n^2->0, and G_order(n^2)->infinity"}
    return {"order": order, "n": n, "total_gap": row["total_gap"],
            "composite_optimal_ray": row["composite_optimal_ray"], "time_relative": row["time_relative"],
            "value_relative": row["value_relative"], "value_relative_power": row["value_relative_power"],
            "analytic_limits": row["analytic_limits"], "finite_row_replaces_general_limit_proof": False}


def absolute_without_time_row(order, n):
    require(type(n) is int and n >= 1, "absolute implication index")
    query = make_query([stage([("a", 0, Fraction(1, n)), ("b", 0, 0)])],
                       components=(("a", order), ("b", order + 1)))
    row = analyze_target(query)["stages"][0]
    require(row["composite_optimal_ray"] == "2" and row["total_gap"] == str(Fraction(1, n)),
            "absolute family zero-time envelope")
    require(row["value_relative"] == str(Fraction(1, 2 * n)) and row["time_relative"] == "infinity",
            "absolute family identities")
    return {"order": order, "n": n, "total_gap": row["total_gap"],
            "composite_optimal_ray": "2", "value_relative": row["value_relative"],
            "time_relative": "infinity", "analytic_limits": {"absolute": "yes", "value": "yes", "time": "no"},
            "finite_row_replaces_general_limit_proof": False}


def permute_query(query):
    result = copy.deepcopy(query)
    result["components"].reverse()
    for row in result["stages"]:
        row["records"].reverse()
    return result


def affine_clock_audit():
    specifications = [
        ([1, 2], [1, 1], [0, 0]),
        ([1, 2], [Fraction(1, 2), 2], [0, Fraction(3, 4)]),
        ([2, 1], [3, Fraction(1, 3)], [Fraction(1, 5), 0]),
        ([1, 3, 3], [3, Fraction(1, 4), 1], [2, 0, Fraction(1, 3)]),
        ([5, 2], [Fraction(7, 2), Fraction(2, 5)], [0, 4]),
    ]
    times = [0, Fraction(1, 10), 1, 19, 100]
    cost_sets = ([0, 0], [Fraction(1, 2), Fraction(1, 4)], [1, 0])
    rows, implication_rows = [], []
    parameter_rows = []
    for orders, slopes, offsets in specifications:
        parameter_rows.append(affine_clock_parameters(orders, slopes, offsets))
        for time in times:
            for original_costs in cost_sets:
                costs = list(original_costs)
                if len(costs) < len(orders):
                    costs += [Fraction(1, 7)] * (len(orders) - len(costs))
                else:
                    costs = costs[:len(orders)]
                rows.append(affine_bound_row(orders, slopes, offsets, time, costs))
        for n in (1, 2, 5, 10):
            implication_rows.append(affine_implication_row(orders, slopes, offsets, n))
    require(parameter_rows[0]["common_time_special_case"], "common-time reduction")
    require(parameter_rows[0]["powered_envelope_lower_constant"] == "1/16", "common lower constant")
    require(parameter_rows[0]["powered_envelope_upper_constant"] == "1024", "common upper constant")
    require(all((row["analytic_limits"]["absolute"], row["analytic_limits"]["value"],
                 row["analytic_limits"]["time"]) == ("no", "yes", "yes")
                for row in implication_rows), "affine conditional implication families")
    return {"rows": rows, "parameter_rows": parameter_rows, "implication_rows": implication_rows,
            "rows_sha256": sha256(canonical_bytes(rows)),
            "parameter_rows_sha256": sha256(canonical_bytes(parameter_rows)),
            "implication_rows_sha256": sha256(canonical_bytes(implication_rows)),
            "counts": {"affine_specification_count": len(specifications), "bound_row_count": len(rows),
                       "analytic_implication_row_count": len(implication_rows),
                       "powered_envelope_bound_check_count": len(rows),
                       "value_power_comparison_check_count": len(rows)},
            "positive_slope_affine_clocks_are_only_apparent_asynchrony_for_value_recovery": True,
            "old_V_to_T_with_eventually_positive_lower_gap_preserved_under_affine_clocks": True,
            "finite_grid_replaces_general_affine_proof": False, "violation_count": 0}


def time_donor_counterexample_audit():
    rows = [donor_family_row(left, right, n)
            for left, right in ORDER_PAIRS for n in (1, 2, 5, 10)]
    rows += [donor_family_row(1, 2, 5, extra_orders=(3,)), donor_family_row(2, 5, 10, extra_orders=(1, 3))]
    require(all(row["analytic_limits"] == {"absolute": "no", "value": "yes", "time": "no"} for row in rows),
            "all donor families separate A, V and T")
    require(all(not row["old_common_time_conditional_V_to_T_survives"] for row in rows), "donor boundary")
    require(all(row["fake_min_common_time"]["legacy_modulus"] == "1" for row in rows), "minimum-time failure")
    require(all(row["fake_max_common_time"]["time_recovery_predicted"] for row in rows), "maximum-time failure")
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"donor_family_row_count": len(rows), "infinite_time_error_check_count": len(rows),
                       "zero_cost_envelope_identity_check_count": len(rows),
                       "minimum_time_reduction_failure_count": len(rows),
                       "maximum_time_reduction_failure_count": len(rows)},
            "general_family": "C=1; one costed component has t=0; one zero-cost donor has t=n; all others are idle",
            "general_limit_proof": "G_a(n)->infinity, hence V=1/F->0 while T=infinity for every n",
            "minimum_or_maximum_component_time_is_a_universal_common_time_reduction": False,
            "zero_cost_time_donation_is_detected_by_finite_stage_metrics_alone": False,
            "finite_rows_replace_general_limit_proof": False, "violation_count": 0}


def general_implication_audit():
    bounded_rows = [bounded_gap_time_row(order, n) for order in ORDERS for n in (1, 2, 5, 10)]
    absolute_rows = [absolute_without_time_row(order, n) for order in ORDERS for n in (1, 2, 5, 10)]
    require(all(row["analytic_limits"]["value"] == "yes" for row in bounded_rows), "bounded C plus T gives V")
    require(all(row["analytic_limits"] == {"absolute": "yes", "value": "yes", "time": "no"}
                for row in absolute_rows), "A gives V but not T")
    return {"bounded_gap_time_rows": bounded_rows, "absolute_rows": absolute_rows,
            "bounded_rows_sha256": sha256(canonical_bytes(bounded_rows)),
            "absolute_rows_sha256": sha256(canonical_bytes(absolute_rows)),
            "counts": {"bounded_gap_time_row_count": len(bounded_rows), "absolute_implication_row_count": len(absolute_rows)},
            "A_to_V_general_proof": "every G_a(t)>=1, so F>=p and 0<=C/F<=C/p",
            "bounded_C_and_T_to_V_general_proof": "if C/F had a bounded-away-from-zero subsequence, finite component cover and bounded C select a component with uniformly positive cost; T->0 forces its time and ray to infinity, contradiction",
            "V_with_positive_lower_C_to_T_under_arbitrary_independent_times": False,
            "analytic_families_replace_general_proofs": False, "violation_count": 0}


def _compare_common_result(query):
    actual = analyze_target(query)
    old_query = to_base_query(query)
    expected = base.analyze_target(old_query)
    require(len(actual["stages"]) == len(expected["stages"]), "common stage count")
    fields = ("total_gap", "composite_optimal_ray", "time_relative", "value_relative", "value_relative_power")
    check_count = 0
    for new_row, old_row in zip(actual["stages"], expected["stages"]):
        for field in fields:
            require(new_row[field] == old_row[field], "common field " + field)
            check_count += 1
        require(new_row["legacy_common_time_recovery_modulus"] == old_row["value_recovery_power_ratio"],
                "legacy modulus")
        check_count += 1
        new_records = {row["component"]: row for row in new_row["records"]}
        for old_record in old_row["records"]:
            new_record = new_records[old_record["component"]]
            require(new_record["optimal_cutoffs"] == old_record["optimal_cutoffs"], "common minimizers")
            require(new_record["optimal_ray"] == old_record["common_optimal_ray_per_component"], "common ray")
            check_count += 2
    return actual, check_count


def previous_common_time_compatibility_audit():
    queries = [base.sample_query(), previous.sample_query(), previous.noncartesian_pair_query()]
    rows, total_checks = [], 0
    for old in queries:
        adapted = from_common_time_query(old)
        result, checks = _compare_common_result(adapted)
        total_checks += checks
        rows.append({"old_schema": old["schema"], "new_schema": adapted["schema"],
                     "stage_count": len(result["stages"]), "semantic_field_check_count": checks,
                     "result_sha256": sha256(canonical_bytes(result)),
                     "old_limsup_certificates_imported": False,
                     "old_candidate_limsup_imported": False})
    require(all(from_common_time_query(query)["schema"] == INPUT_SCHEMA for query in queries), "explicit adapters")
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"old_query_count": len(rows), "semantic_field_check_count": total_checks},
            "old_schema_directly_accepted_by_new_parser": False,
            "common_time_is_exact_special_case_not_relaxed_guess": True,
            "old_limsup_certificates_silently_reused": False, "violation_count": 0}


def finite_independent_time_census():
    rows = []
    counts = {"query_count": 0, "record_count": 0, "finite_line_check_count": 0,
              "aggregate_envelope_identity_count": 0, "time_relative_identity_count": 0,
              "value_power_identity_count": 0, "permutation_invariance_check_count": 0,
              "common_time_base_comparison_count": 0, "common_time_semantic_field_check_count": 0,
              "independent_time_query_count": 0}
    for orders in ORDER_PAIRS:
        for times in TIME_PAIRS:
            for costs in COST_PAIRS:
                query = make_query([stage([("a", times[0], costs[0]), ("b", times[1], costs[1])])],
                                   components=(("a", orders[0]), ("b", orders[1])), level="3/4")
                result = analyze_target(query)
                row = result["stages"][0]
                for record in row["records"]:
                    order, time = record["order"], Fraction(record["time"])
                    ray = Fraction(record["optimal_ray"])
                    cutoff = record["optimal_cutoffs"][0]
                    for candidate in range(max(0, cutoff - 2), cutoff + 5):
                        require(ray <= base.affine_line(order, candidate, time), "finite neighboring line")
                        counts["finite_line_check_count"] += 1
                gap = sum(map(Fraction, costs), Fraction(0))
                envelope = sum((Fraction(record["optimal_ray"]) for record in row["records"]), Fraction(0))
                require(gap == Fraction(row["total_gap"]) and envelope == Fraction(row["composite_optimal_ray"]),
                        "aggregate envelope identity")
                counts["aggregate_envelope_identity_count"] += 1
                require((gap / envelope) ** (min(orders) + 1) == Fraction(row["value_relative_power"]),
                        "value power identity")
                counts["value_power_identity_count"] += 1
                local = [local_time_relative(cost, Fraction(time))[0] for cost, time in zip(costs, times)]
                require(str(sum_extended(local)) == row["time_relative"], "time identity")
                counts["time_relative_identity_count"] += 1
                require(canonical_bytes(result) == canonical_bytes(analyze_target(permute_query(query))),
                        "component and record permutation")
                counts["permutation_invariance_check_count"] += 1
                if len(set(times)) == 1:
                    _, field_checks = _compare_common_result(query)
                    counts["common_time_base_comparison_count"] += 1
                    counts["common_time_semantic_field_check_count"] += field_checks
                else:
                    counts["independent_time_query_count"] += 1
                counts["query_count"] += 1
                counts["record_count"] += 2
                rows.append({"orders": list(orders), "times": list(map(str, times)),
                             "costs": list(map(str, costs)), "time_regime": row["time_regime"],
                             "total_gap": row["total_gap"], "composite_optimal_ray": row["composite_optimal_ray"],
                             "time_relative": row["time_relative"], "value_relative": row["value_relative"],
                             "value_relative_power": row["value_relative_power"]})
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)), "counts": counts,
            "finite_grid_replaces_general_independent_time_proof": False,
            "finite_rows_infer_clock_or_limit_law": False, "violation_count": 0}


def external_example_queries():
    bounded = make_query([stage([("costed", 25, 1), ("idle", 0, 0)])],
                         components=(("costed", 2), ("idle", 3)))
    absolute = make_query([stage([("a", 0, Fraction(1, 5)), ("b", 0, 0)])],
                          components=(("a", 1), ("b", 2)))
    return [sample_query(), donor_query(5), from_common_time_query(base.sample_query()), bounded, absolute]


def external_examples():
    rows = []
    semantic_fields = ("total_gap", "composite_optimal_ray", "time_relative", "value_relative",
                       "value_relative_power", "legacy_common_time_recovery_modulus")
    check_count = 0
    for index, query in enumerate(external_example_queries()):
        baseline = analyze_target(query)
        permuted = analyze_target(permute_query(query))
        require(canonical_bytes(baseline) == canonical_bytes(permuted), "external permutation")
        for left, right in zip(baseline["stages"], permuted["stages"]):
            for field in semantic_fields:
                require(left[field] == right[field], "external semantic field")
                check_count += 1
        rows.append({"name": ("standard_mixed", "time_donor", "explicit_common_time_adapter",
                              "bounded_gap_time", "absolute_without_time")[index],
                     "input_sha256": sha256(canonical_bytes(query)),
                     "result_sha256": sha256(canonical_bytes(baseline)),
                     "stage_count": len(baseline["stages"]), "permutation_invariant": True,
                     "limit_inferred_from_finite_input": False})
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"external_example_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": check_count},
            "finite_external_examples_replace_general_proof": False, "violation_count": 0}


def finite_prefix_audit():
    queries = external_example_queries()
    rows, semantic_checks = [], 0
    fields = ("time_regime", "common_time", "component_count", "lowest_order", "growth_power_denominator",
              "records", "total_gap", "composite_optimal_ray", "time_relative", "time_relative_status",
              "value_relative", "value_relative_power", "legacy_common_time_recovery_modulus",
              "common_time_comparison", "zero_time_positive_cost_components", "zero_cost_positive_time_components",
              "stage_absolute_level", "exact_optimal", "finite_stage_limit_claimed")
    for index, query in enumerate(queries):
        prefix_records = [{"component": row["component"], "time": "0", "prefix_cost": "7"}
                          for row in query["components"]]
        prefixed = copy.deepcopy(query)
        prefixed["stages"] = [{"records": prefix_records}] + prefixed["stages"]
        baseline = analyze_target(query)
        result = analyze_target(prefixed)
        require(len(result["stages"]) == len(baseline["stages"]) + 1, "prefix length")
        for old_row, new_row in zip(baseline["stages"], result["stages"][1:]):
            for field in fields:
                require(old_row[field] == new_row[field], "finite prefix semantic invariance")
                semantic_checks += 1
        rows.append({"query_index": index, "prefix_stage_count": 1,
                     "suffix_stage_count": len(baseline["stages"]),
                     "suffix_semantics_invariant": True,
                     "prefix_proves_any_limsup_or_recovery_limit": False})
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"prefixed_query_count": len(rows), "semantic_invariance_check_count": semantic_checks},
            "finite_prefix_may_be_prepended_without_changing_tail_limits": True,
            "finite_prefix_alone_proves_limit": False, "violation_count": 0}


def invalid_input_audit():
    cases = []

    def add(name, mutation):
        query = copy.deepcopy(sample_query())
        mutation(query)
        cases.append((name, query))

    add("wrong_schema", lambda q: q.update(schema="wrong"))
    add("extra_top_field", lambda q: q.update(extra=0))
    add("missing_components", lambda q: q.pop("components"))
    add("empty_components", lambda q: q.update(components=[]))
    add("duplicate_component", lambda q: q["components"].append(copy.deepcopy(q["components"][0])))
    add("missing_component_order", lambda q: q["components"][0].pop("order"))
    add("boolean_order", lambda q: q["components"][0].update(order=True))
    add("zero_order", lambda q: q["components"][0].update(order=0))
    add("float_order", lambda q: q["components"][0].update(order=1.0))
    add("empty_component_name", lambda q: q["components"][0].update(component=""))
    add("missing_level", lambda q: q.pop("level"))
    add("negative_level", lambda q: q.update(level="-1"))
    add("boolean_level", lambda q: q.update(level=True))
    add("null_stages", lambda q: q.update(stages=None))
    add("old_common_time_stage", lambda q: q["stages"].__setitem__(0,
            {"common_time": "0", "records": q["stages"][0]["records"]}))
    add("extra_stage_field", lambda q: q["stages"][0].update(common_time="0"))
    add("missing_records", lambda q: q["stages"][0].pop("records"))
    add("empty_records", lambda q: q["stages"][0].update(records=[]))
    add("duplicate_record_component", lambda q: q["stages"][0]["records"].append(
            copy.deepcopy(q["stages"][0]["records"][0])))
    add("unknown_record_component", lambda q: q["stages"][0]["records"].append(
            {"component": "unknown", "time": "0", "prefix_cost": "0"}))
    add("missing_record_coverage", lambda q: q["stages"][0]["records"].pop())
    add("extra_record_field", lambda q: q["stages"][0]["records"][0].update(extra=0))
    add("negative_time", lambda q: q["stages"][0]["records"][0].update(time="-1"))
    add("negative_cost", lambda q: q["stages"][0]["records"][0].update(prefix_cost="-1"))
    add("float_time", lambda q: q["stages"][0]["records"][0].update(time=0.5))
    add("boolean_cost", lambda q: q["stages"][0]["records"][0].update(prefix_cost=True))
    add("null_time", lambda q: q["stages"][0]["records"][0].update(time=None))
    add("old_record_without_time", lambda q: q["stages"][0]["records"][0].pop("time"))
    add("nonobject_stage", lambda q: q["stages"].__setitem__(0, None))
    add("nonobject_record", lambda q: q["stages"][0]["records"].__setitem__(0, None))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    raw_cases = [("invalid_utf8", b"\xff"), ("malformed_json", b"{"),
                 ("nan_constant", b'{"schema":NaN}'), ("infinity_constant", b'{"schema":Infinity}'),
                 ("duplicate_json_key", b'{"schema":"x","schema":"y"}'),
                 ("json_float", canonical_bytes(sample_query()).replace(b'"level":"1"', b'"level":1.0'))]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    violations = [row["name"] for row in rows if not row["rejected"]]
    require(not violations, "invalid inputs must be rejected")
    return {"rows": rows, "invalid_case_count": len(rows), "violation_count": len(violations),
            "all_invalid_cases_rejected": True}


def build_audit():
    affine = affine_clock_audit()
    donor = time_donor_counterexample_audit()
    implications = general_implication_audit()
    finite = finite_independent_time_census()
    compatibility = previous_common_time_compatibility_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (affine, donor, implications, finite, compatibility, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-recovery-limsup-realization-fibers.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round099 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 100, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-recovery-limsup-realization-fibers.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "construction": {
                "round099_claims_used_as_direct_predecessor": ["B01-T238", "B01-T239"],
                "round089_global_envelope_comparison_used": ["B01-T218", "B01-T219"],
                "main_uses_proved_minimizer_set_and_sorted_aggregation": True,
                "independent_uses_own_bisection_and_reverse_aggregation": True,
                "strict_independent_time_query_schema": True,
                "explicit_common_time_adapters_only": True,
                "affine_clock_audit_separately_named": True,
                "time_donor_counterexample_audit_separately_named": True,
                "general_implication_audit_separately_named": True,
                "finite_independent_time_census_separately_named": True,
                "previous_common_time_compatibility_audit_separately_named": True,
                "finite_prefix_audit_separately_named": True,
                "reads_saved_round100_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "finite_samples_used_as_general_limit_proof": False,
                "finite_stages_used_to_infer_clock_law": False,
                "independent_cutoff_stale_candidate_confused_with_own_time_reoptimization": False},
            "definitions": {
                "component_time": "each component has its own arbitrary nonnegative time t_alpha,n",
                "gap": "C_n=sum_alpha c_alpha,n after reoptimization at t_alpha,n",
                "envelope": "F_n=sum_alpha G_{a_alpha}(t_alpha,n)",
                "value_relative": "V_n=C_n/F_n",
                "generalized_value_power": "Q_n=(C_n/F_n)^(m+1)",
                "time_relative": "T_n=sum_alpha theta(c_alpha,n,t_alpha,n), theta=0 at c=0, c/t at c,t>0, infinity at c>0=t",
                "affine_apparent_asynchrony": "t_alpha=lambda_alpha*t+delta_alpha with positive rational slopes and nonnegative offsets",
                "zero_cost_time_donor": "a zero-cost component contributes its growing ray to F but contributes neither C nor T"},
            "affine_clock_audit": affine,
            "time_donor_counterexample_audit": donor,
            "general_implication_audit": implications,
            "finite_independent_time_census": finite,
            "previous_common_time_compatibility_audit": compatibility,
            "finite_prefix_audit": prefixes,
            "external_examples": external, "invalid_input_audit": invalid,
            "boundaries": {
                "fixed_finite_positive_integer_algebraic_tail_components_covered": True,
                "each_component_reoptimized_at_its_own_time": True,
                "independent_component_time_stage_metrics_covered": True,
                "positive_slope_affine_clock_value_modulus_equivalence_proved": True,
                "positive_slope_affine_conditional_V_to_T_preservation_proved": True,
                "general_A_to_V_under_independent_times_proved": True,
                "bounded_C_and_zero_T_to_V_under_independent_times_proved": True,
                "zero_cost_time_donor_counterexample_proved": True,
                "old_common_time_V_to_T_with_positive_lower_C_migrates_unconditionally": False,
                "minimum_or_maximum_time_is_universal_scalar_reduction": False,
                "arbitrary_independent_time_exact_limsup_triples_classified": False,
                "independent_time_joint_regions_projections_or_fibers_classified": False,
                "arbitrary_independent_time_synchronization_performed": False,
                "stale_independent_cutoff_recovery_repeated": False,
                "arbitrary_real_exact_inputs_accepted": False,
                "arbitrary_real_orders_covered": False,
                "infinite_component_families_covered": False,
                "finite_stage_list_proves_recovery_limit": False,
                "finite_grid_used_as_general_proof": False,
                "round066_formal_objects_created": False},
            "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL"}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--analyze")
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args(argv)
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else Path(args.analyze).read_bytes()
        sys.stdout.buffer.write(canonical_bytes(analyze_input_bytes(raw)) + b"\n")
        return 0
    if args.sample:
        sys.stdout.buffer.write(canonical_bytes(sample_query()) + b"\n")
        return 0
    if args.verify or args.replay_read_only:
        saved = read_witness()
        sys.stdout.buffer.write(canonical_bytes(audit_payload(saved)) + b"\n")
        return 0
    audit = build_audit()
    sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
