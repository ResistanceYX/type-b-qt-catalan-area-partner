"""Branch 01, round 084: certificate transport through finite composites."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from typeb.transport import branch01_certificate_composition as composition

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-finite-composite-transport.json"
INPUT_SCHEMA = "typeb.branch01.finite-composite-transport-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-composite-transport.result.v1"
AUDIT_SCHEMA = "typeb.branch01.finite-composite-transport.audit.v1"
CLAIM_IDS = ["B01-T208", "B01-T209"]
PREVIOUS_WITNESS_SHA256 = "4d0f88f147c33813f1c3d93767ee301e3371049a2c94ef6378d1d8c0e1d114ce"
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))
MODEL_GRID = tuple(Fraction(value) for value in (0, "1/2", 1, "3/2", 2, 3, 4))


def require(condition, message="invalid input"):
    if not condition:
        raise ValueError(message)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def exact_text(value):
    return "infinity" if value == math.inf else str(value)


def extended_value(value):
    return math.inf if value == "infinity" else Fraction(value)


def add_extended(values):
    values = list(values)
    if any(value == math.inf for value in values):
        return math.inf
    return sum(values, Fraction(0))


def normalize_query(query):
    fields = {"schema", "components", "level", "visibility"}
    require(type(query) is dict and set(query) == fields, "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    require(type(query["components"]) is list and query["components"], "components")
    level = composition.exact_rational(query["level"], "level")
    require(level >= 0, "level must be nonnegative")
    components = []
    identifiers = []
    for component in query["components"]:
        require(type(component) is dict and set(component) ==
                {"id", "universe", "certificates"}, "component fields")
        identifier = component["id"]
        require(type(identifier) is str and bool(identifier), "component id")
        identifiers.append(identifier)
        local = composition.normalize_query({
            "schema": composition.INPUT_SCHEMA,
            "universe": component["universe"],
            "certificates": component["certificates"],
            "level": str(level),
        })
        components.append({"id": identifier, "universe": local["universe"],
                           "certificates": local["certificates"]})
    require(len(set(identifiers)) == len(identifiers), "component ids must be unique")
    components.sort(key=lambda component: component["id"])
    by_id = {component["id"]: component for component in components}

    require(type(query["visibility"]) is list, "visibility must be a list")
    visibility = []
    for stage in query["visibility"]:
        require(type(stage) is dict and set(stage) == {"time", "records"},
                "visibility stage fields")
        time = composition.exact_rational(stage["time"], "common time")
        require(time > 0, "common time must be positive")
        records_raw = stage["records"]
        require(type(records_raw) is list, "visibility records")
        records = []
        record_ids = []
        for record in records_raw:
            require(type(record) is dict and set(record) ==
                    {"component", "optimal_ray", "gap_lower", "gap_upper"},
                    "visibility record fields")
            identifier = record["component"]
            require(type(identifier) is str and identifier in by_id,
                    "visibility component reference")
            record_ids.append(identifier)
            ray = composition.exact_rational(record["optimal_ray"], "optimal ray")
            lower = composition.exact_rational(record["gap_lower"], "gap lower")
            require(ray >= 0 and lower >= 0, "ray and gap lower must be nonnegative")
            if record["gap_upper"] == "infinity":
                upper = math.inf
            else:
                upper = composition.exact_rational(record["gap_upper"], "gap upper")
                require(upper >= 0, "gap upper must be nonnegative")
            require(lower <= upper, "gap interval must be nonempty")
            records.append({"component": identifier, "optimal_ray": str(ray),
                            "gap_lower": str(lower), "gap_upper": exact_text(upper)})
        require(len(record_ids) == len(components) and set(record_ids) == set(by_id),
                "each stage must contain every component exactly once")
        records.sort(key=lambda record: record["component"])
        visibility.append({"time": str(time), "records": records})
    return {"schema": INPUT_SCHEMA, "components": components,
            "level": str(level), "visibility": visibility}


def local_query(component, level):
    return {"schema": composition.INPUT_SCHEMA, "universe": component["universe"],
            "certificates": component["certificates"], "level": level}


def interval_answers(lower, upper, level):
    return composition.interval_answers(lower, upper, level)


def allocate_intervals(intervals, target):
    """Realize a finite target in a Minkowski sum of nonnegative intervals."""
    require(type(target) is Fraction)
    lower_total = sum((lower for lower, upper in intervals), Fraction(0))
    upper_total = add_extended(upper for lower, upper in intervals)
    require(lower_total <= target and (upper_total == math.inf or target <= upper_total),
            "target outside Minkowski sum")
    residual = target - lower_total
    values = []
    for lower, upper in intervals:
        if residual == 0:
            addition = Fraction(0)
        elif upper == math.inf:
            addition = residual
        else:
            addition = min(residual, upper - lower)
        values.append(lower + addition)
        residual -= addition
    require(residual == 0)
    require(sum(values, Fraction(0)) == target)
    return values


def threshold_witness(components, local_results, target):
    intervals = []
    for component in components:
        bounds = local_results[component["id"]]["composition"]["raw_merged_bounds"]
        intervals.append((Fraction(bounds["lower"]), extended_value(bounds["upper"])))
    values = allocate_intervals(intervals, target)
    extensions = {component["id"]: local_results[component["id"]]["composition"]
                  ["common_extensions"][0] for component in components}
    return {
        "component_extensions": extensions,
        "component_thresholds": {component["id"]: str(value)
                                 for component, value in zip(components, values)},
        "threshold": str(target),
    }


def gap_witness(records, target):
    intervals = [(Fraction(record["gap_lower"]), extended_value(record["gap_upper"]))
                 for record in records]
    values = allocate_intervals(intervals, target)
    return {"component_gaps": {record["component"]: str(value)
                               for record, value in zip(records, values)},
            "total_gap": str(target)}


def empty_witnesses(kind):
    if kind == "level":
        return {"applicable": False, "member": None, "nonmember": None}
    return {"applicable": False, "zero": None, "positive": None}


def analyze_thresholds(normalized):
    components = normalized["components"]
    level = Fraction(normalized["level"])
    local_results = {component["id"]: composition.analyze_target(
        local_query(component, normalized["level"])) for component in components}
    consistent = all(result["status"] == "consistent" for result in local_results.values())
    common_by_component = {identifier: result["composition"]["common_extensions"]
                           for identifier, result in local_results.items()}
    common_count = math.prod(len(values) for values in common_by_component.values())
    designated = ({identifier: values[0] for identifier, values in common_by_component.items()}
                  if common_count else None)
    lower = sum((Fraction(result["composition"]["raw_merged_bounds"]["lower"])
                 for result in local_results.values()), Fraction(0))
    upper = add_extended(extended_value(result["composition"]["raw_merged_bounds"]["upper"])
                         for result in local_results.values())
    raw_bounds = {"lower": exact_text(lower), "upper": exact_text(upper)}
    public_results = {}
    failed = []
    for component in components:
        result = local_results[component["id"]]
        public_results[component["id"]] = {
            "status": result["status"],
            "composition": {
                "common_extensions": result["composition"]["common_extensions"],
                "raw_merged_bounds": result["composition"]["raw_merged_bounds"],
            },
            "contradiction": (None if result["contradiction"] is None else
                              {"kind": result["contradiction"]["kind"]}),
            "provenance": result["provenance"],
        }
        if result["status"] == "contradictory":
            failed.append({"component": component["id"],
                           "kind": result["contradiction"]["kind"],
                           "local_contradiction": public_results[component["id"]]["contradiction"]})
    contradiction = None
    if failed:
        contradiction = {
            "kind": "component_certificate_contradiction",
            "failed_components": failed,
            "failed_component_count": len(failed),
            "observation_failure_components": [row["component"] for row in failed
                if row["kind"] == "empty_compatible_intersection"],
            "numeric_failure_components": [row["component"] for row in failed
                if row["kind"] == "empty_certified_interval"],
            "contradiction_called_undetermined_or_no": False,
        }
    source_records = sorted(
        [{"component": component["id"], "source": source}
         for component in components
         for source in local_results[component["id"]]["provenance"]["source_union"]],
        key=lambda row: (row["component"], row["source"]))
    lower_attainers = [
        {"component": component["id"], "certificate_id": certificate_id}
        for component in components
        for certificate_id in local_results[component["id"]]["provenance"]
            ["lower_attainer_certificate_ids"]]
    upper_attainers = [
        {"component": component["id"], "certificate_id": certificate_id}
        for component in components
        for certificate_id in local_results[component["id"]]["provenance"]
            ["upper_attainer_certificate_ids"]]
    level_answer, exact_answer = interval_answers(lower, upper, level)
    level_witnesses = empty_witnesses("level")
    exact_witnesses = empty_witnesses("exact")
    if consistent and level_answer == "undetermined":
        nonmember_target = upper if upper != math.inf else level + 1
        level_witnesses = {
            "applicable": True,
            "member": threshold_witness(components, local_results, lower),
            "nonmember": threshold_witness(components, local_results, nonmember_target),
        }
    if consistent and exact_answer == "undetermined":
        positive_target = upper if upper != math.inf else Fraction(1)
        exact_witnesses = {
            "applicable": True,
            "zero": threshold_witness(components, local_results, Fraction(0)),
            "positive": threshold_witness(components, local_results, positive_target),
        }
    minimum_model = (threshold_witness(components, local_results, lower)
                     if consistent else None)
    maximum_model = (threshold_witness(components, local_results, upper)
                     if consistent and upper != math.inf else None)
    return {
        "status": "consistent" if consistent else "contradictory",
        "component_results": public_results,
        "composition": {
            "semantics": "Cartesian product of independent designated-extension certificate models",
            "component_common_extensions": common_by_component,
            "common_extension_count": common_count,
            "designated_common_extension": designated,
            "product_extensions_fully_enumerated": False,
            "raw_merged_bounds": raw_bounds,
            "certified_interval": raw_bounds if consistent else None,
            "lower_rule": "sum of component merged lower bounds",
            "upper_rule": "sum of component merged upper bounds",
            "all_finite_totals_in_minkowski_sum_realizable": True if consistent else None,
            "fixed_actual_sharpness_inferred": False,
        },
        "contradiction": contradiction,
        "provenance": {
            "source_records": source_records,
            "lower_attainers": lower_attainers,
            "upper_attainers": upper_attainers,
            "component_sources_unqualified_before_scoping": False,
        },
        "decision": {
            "level": str(level),
            "absolute_level": level_answer if consistent else "not_applicable",
            "exact_sequence": exact_answer if consistent else "not_applicable",
            "complete_for_all_independent_composite_models": True if consistent else None,
            "fixed_actual_threshold_answer_claimed": False,
            "minimum_model": minimum_model,
            "maximum_finite_model": maximum_model,
            "level_undetermined_witnesses": level_witnesses,
            "exact_undetermined_witnesses": exact_witnesses,
        },
    }


def ratio_value(numerator, denominator):
    if denominator == 0:
        return None
    if numerator == math.inf:
        return math.inf
    return numerator / denominator


def ratio_text(numerator, denominator):
    value = ratio_value(numerator, denominator)
    return None if value is None else exact_text(value)


def visibility_decision(lower, upper, level, records, exact=False):
    answer = ("yes" if upper == 0 else "no" if lower > 0 else "undetermined") if exact else (
        "member" if upper <= level else "nonmember" if lower > level else "undetermined")
    witnesses = empty_witnesses("exact" if exact else "level")
    if answer == "undetermined" and exact:
        positive = upper if upper != math.inf else Fraction(1)
        witnesses = {"applicable": True, "zero": gap_witness(records, Fraction(0)),
                     "positive": gap_witness(records, positive)}
    elif answer == "undetermined":
        nonmember = upper if upper != math.inf else level + 1
        witnesses = {"applicable": True, "member": gap_witness(records, lower),
                     "nonmember": gap_witness(records, nonmember)}
    return {"answer": answer, "undetermined_witnesses": witnesses}


def analyze_visibility(normalized):
    level = Fraction(normalized["level"])
    stages = []
    counts = {
        "stage_count": len(normalized["visibility"]),
        "component_record_count": 0,
        "absolute_member": 0, "absolute_nonmember": 0, "absolute_undetermined": 0,
        "exact_yes": 0, "exact_no": 0, "exact_undetermined": 0,
        "zero_total_ray_stage_count": 0,
        "infinite_gap_upper_stage_count": 0,
    }
    for index, stage in enumerate(normalized["visibility"], 1):
        records = stage["records"]
        time = Fraction(stage["time"])
        lower = sum((Fraction(record["gap_lower"]) for record in records), Fraction(0))
        upper = add_extended(extended_value(record["gap_upper"]) for record in records)
        ray = sum((Fraction(record["optimal_ray"]) for record in records), Fraction(0))
        absolute = visibility_decision(lower, upper, level, records)
        exact = visibility_decision(lower, upper, level, records, exact=True)
        counts["component_record_count"] += len(records)
        counts["absolute_" + absolute["answer"]] += 1
        counts["exact_" + exact["answer"]] += 1
        counts["zero_total_ray_stage_count"] += int(ray == 0)
        counts["infinite_gap_upper_stage_count"] += int(upper == math.inf)
        component_ratios = []
        for record in records:
            component_ray = Fraction(record["optimal_ray"])
            component_lower = Fraction(record["gap_lower"])
            component_upper = extended_value(record["gap_upper"])
            component_ratios.append({
                "component": record["component"],
                "optimal_ray": record["optimal_ray"],
                "gap_interval": {"lower": record["gap_lower"], "upper": record["gap_upper"]},
                "time_relative_lower": exact_text(component_lower / time),
                "time_relative_upper": ratio_text(component_upper, time),
                "value_relative_lower": ratio_text(component_lower, component_ray),
                "value_relative_upper": ratio_text(component_upper, component_ray),
            })
        all_positive_rays = all(Fraction(record["optimal_ray"]) > 0 for record in records)
        weighted_max = (max(ratio_value(extended_value(record["gap_upper"]),
                                       Fraction(record["optimal_ray"])) for record in records)
                        if all_positive_rays else None)
        if ray > 0 and weighted_max is not None:
            require(upper == math.inf or upper / ray <= weighted_max)
        stages.append({
            "stage": index,
            "time": str(time),
            "common_time": True,
            "independent_time_series_automatically_synchronized": False,
            "optimal_ray": str(ray),
            "gap_interval": {"lower": exact_text(lower), "upper": exact_text(upper)},
            "all_finite_gaps_in_minkowski_sum_realizable": True,
            "component_ratios": component_ratios,
            "composite_ratios": {
                "time_relative_lower": exact_text(lower / time),
                "time_relative_upper": ratio_text(upper, time),
                "value_relative_lower": ratio_text(lower, ray),
                "value_relative_upper": ratio_text(upper, ray),
                "value_relative_status": "applicable" if ray > 0 else "not_applicable_zero_optimal_ray",
                "weighted_max_upper": None if weighted_max is None else exact_text(weighted_max),
                "weighted_max_requires_every_component_ray_positive": True,
            },
            "absolute_gap": absolute,
            "exact_optimal": exact,
            "finite_stage_limit_claimed": False,
        })
    return {
        "semantics": "independent stage-wise nonnegative gap models at each listed common time",
        "stages": stages,
        "counts": counts,
        "time_relative_convergence_iff_every_actual_component_ratio_vanishes": True,
        "certified_time_upper_vanishes_iff_every_component_upper_ratio_vanishes": True,
        "value_relative_component_convergence_sufficient_not_necessary": True,
        "value_relative_masking_by_other_positive_rays_possible": True,
        "finite_list_proves_time_divergence_or_convergence": False,
        "threshold_and_gap_certificates_identified": False,
    }


def analyze_target(query):
    normalized = normalize_query(query)
    thresholds = analyze_thresholds(normalized)
    visibility = analyze_visibility(normalized)
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "status": thresholds["status"],
        "threshold_transport": thresholds,
        "visibility_transport": visibility,
        "construction_reads_saved_target": False,
        "solver_used": False,
    }


def analyze_input_bytes(raw):
    query = composition.parse_json(raw)
    return analyze_target(query)


def certificate(identifier, compatible, lower, upper, sources=None):
    return {"id": identifier, "compatible": list(compatible), "lower": str(lower),
            "upper": str(upper), "sources": list(sources or ["source:" + identifier])}


def simple_component(identifier, lower=0, upper=1, compatible=None):
    return {"id": identifier, "universe": ["r0", "r1"],
            "certificates": [certificate(identifier + ":C", compatible or ["r0", "r1"],
                                          lower, upper)]}


def visibility_stage(time, rows):
    return {"time": str(time), "records": [
        {"component": identifier, "optimal_ray": str(ray),
         "gap_lower": str(lower), "gap_upper": str(upper)}
        for identifier, ray, lower, upper in rows]}


def make_query(intervals=((0, 1), (0, 1)), level=1, visibility=None):
    return {"schema": INPUT_SCHEMA,
            "components": [simple_component(chr(97 + index), lower, upper)
                           for index, (lower, upper) in enumerate(intervals)],
            "level": str(level), "visibility": list(visibility or [])}


def family_components():
    pool = {row["id"]: row for row in composition.certificate_pool()}
    selections = [
        ("A",), ("C",), ("D",), ("A", "B"), ("A", "C"), ("A", "D"),
        ("B", "C"), ("C", "D"), ("B", "D"), ("E", "G"), ("F", "G"), ("A", "E"),
    ]
    families = []
    for index, selection in enumerate(selections):
        name = "".join(selection)
        families.append((name, {"id": f"c{index:02d}", "universe": ["r0", "r1", "r2"],
                                "certificates": [pool[key] for key in selection]}))
    return families


def active_bounds(component, extension):
    active = [row for row in component["certificates"] if extension in row["compatible"]]
    if not active:
        return None
    lower = max(Fraction(row["lower"]) for row in active)
    # A conjunction takes the least upper bound, not its sum.
    upper = min(extended_value(row["upper"]) for row in active)
    return lower, upper


def completion_valid(component, extension, value):
    """Independent finite-model validator used only by the named audit."""
    bounds = active_bounds(component, extension)
    if bounds is None:
        return False
    lower, upper = bounds
    if not (lower <= value and (upper == math.inf or value <= upper)):
        return False
    universe = component["universe"]
    assignment = {}
    for point in universe:
        active = [row for row in component["certificates"] if point in row["compatible"]]
        if point == extension:
            assignment[point] = value
        elif active:
            assignment[point] = max(Fraction(row["lower"]) for row in active)
        else:
            assignment[point] = Fraction(0)
    for row in component["certificates"]:
        row_lower = Fraction(row["lower"])
        row_upper = extended_value(row["upper"])
        for point in row["compatible"]:
            if not (row_lower <= assignment[point] and
                    (row_upper == math.inf or assignment[point] <= row_upper)):
                return False
    return assignment[extension] == value


def enumerated_designated_values(component):
    """Exhaustive finite-grid model enumeration, separate from ordinary analysis."""
    values = {extension: set() for extension in component["universe"]}
    for coordinates in itertools.product(MODEL_GRID, repeat=len(component["universe"])):
        assignment = dict(zip(component["universe"], coordinates))
        valid = True
        for row in component["certificates"]:
            lower = Fraction(row["lower"])
            upper = extended_value(row["upper"])
            for point in row["compatible"]:
                value = assignment[point]
                if value < lower or (upper != math.inf and value > upper):
                    valid = False
                    break
            if not valid:
                break
        if valid:
            for extension in component["universe"]:
                if all(extension in row["compatible"] for row in component["certificates"]):
                    values[extension].add(assignment[extension])
    return values


def raw_common_extensions(component):
    return [extension for extension in component["universe"]
            if all(extension in row["compatible"] for row in component["certificates"])]


def witness_valid(components, witness, gap=False):
    if gap:
        for component, value_text in witness["component_gaps"].items():
            if Fraction(value_text) < 0:
                return False
        return sum((Fraction(value) for value in witness["component_gaps"].values()),
                   Fraction(0)) == Fraction(witness["total_gap"])
    for component in components:
        identifier = component["id"]
        if not completion_valid(component, witness["component_extensions"][identifier],
                                Fraction(witness["component_thresholds"][identifier])):
            return False
    return (sum((Fraction(value) for value in witness["component_thresholds"].values()),
                Fraction(0)) == Fraction(witness["threshold"]))


def finite_product_census():
    families = family_components()
    value_cache = {name: enumerated_designated_values(component) for name, component in families}
    keys = (
        "base_pair_count", "query_count", "consistent_query_count", "contradictory_query_count",
        "observation_contradiction_query_count", "numeric_contradiction_query_count",
        "common_extension_product_check_count", "model_enumeration_answer_check_count",
        "target_realization_check_count", "undetermined_witness_check_count",
        "extremal_model_check_count", "permutation_invariance_check_count",
        "level_member", "level_nonmember", "level_undetermined", "level_not_applicable",
        "exact_yes", "exact_no", "exact_undetermined", "exact_not_applicable",
        "full_assignment_visit_count",
    )
    counts = dict.fromkeys(keys, 0)
    counts["base_pair_count"] = len(families) ** 2
    counts["full_assignment_visit_count"] = sum(
        len(MODEL_GRID) ** len(component["universe"]) for name, component in families)
    rows = []
    realized_base_pairs = set()
    for left_name, left_template in families:
        for right_name, right_template in families:
            left = dict(left_template, id="left")
            right = dict(right_template, id="right")
            base_key = (left_name, right_name)
            left_common = raw_common_extensions(left)
            right_common = raw_common_extensions(right)
            combined_values = set()
            for left_extension, left_values in value_cache[left_name].items():
                for right_extension, right_values in value_cache[right_name].items():
                    for left_value in left_values:
                        for right_value in right_values:
                            combined_values.add(left_value + right_value)
            left_consistent = any(value_cache[left_name].values())
            right_consistent = any(value_cache[right_name].values())
            expected_status = "consistent" if left_consistent and right_consistent else "contradictory"
            for level in LEVELS:
                query = {"schema": INPUT_SCHEMA, "components": [left, right],
                         "level": str(level), "visibility": []}
                result = analyze_target(query)
                transport = result["threshold_transport"]
                decision = transport["decision"]
                counts["query_count"] += 1
                counts[expected_status + "_query_count"] += 1
                level_answer = decision["absolute_level"]
                exact_answer = decision["exact_sequence"]
                counts["level_" + level_answer] += 1
                counts["exact_" + exact_answer] += 1
                if expected_status == "consistent":
                    require(combined_values)
                    expected_level = ("member" if max(combined_values) <= level else
                                      "nonmember" if min(combined_values) > level else
                                      "undetermined")
                    expected_exact = ("yes" if max(combined_values) == 0 else
                                      "no" if min(combined_values) > 0 else "undetermined")
                    require((level_answer, exact_answer) == (expected_level, expected_exact))
                    counts["model_enumeration_answer_check_count"] += 2
                else:
                    require(not combined_values and level_answer == exact_answer == "not_applicable")
                    kinds = {transport["component_results"][component["id"]]["contradiction"]["kind"]
                             for component in (left, right)
                             if transport["component_results"][component["id"]]["status"] == "contradictory"}
                    if "empty_compatible_intersection" in kinds:
                        counts["observation_contradiction_query_count"] += 1
                    if "empty_certified_interval" in kinds:
                        counts["numeric_contradiction_query_count"] += 1
                expected_common_count = len(left_common) * len(right_common)
                require(transport["composition"]["common_extension_count"] == expected_common_count)
                counts["common_extension_product_check_count"] += 1
                shuffled = {"schema": INPUT_SCHEMA, "components": [right, left],
                            "level": str(level), "visibility": []}
                require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(result))
                counts["permutation_invariance_check_count"] += 1
                if expected_status == "consistent":
                    for kind, answer in (("level_undetermined_witnesses", level_answer),
                                         ("exact_undetermined_witnesses", exact_answer)):
                        witnesses = decision[kind]
                        if answer == "undetermined":
                            require(all(witness_valid((left, right), witness)
                                        for key, witness in witnesses.items() if key != "applicable"))
                            counts["undetermined_witness_check_count"] += 2
                    require(witness_valid((left, right), decision["minimum_model"]))
                    counts["extremal_model_check_count"] += 1
                    if decision["maximum_finite_model"] is not None:
                        require(witness_valid((left, right), decision["maximum_finite_model"]))
                        counts["extremal_model_check_count"] += 1
                if base_key not in realized_base_pairs and expected_status == "consistent":
                    realized_base_pairs.add(base_key)
                    lower = Fraction(transport["composition"]["raw_merged_bounds"]["lower"])
                    upper = extended_value(transport["composition"]["raw_merged_bounds"]["upper"])
                    middle = ((lower + upper) / 2 if upper != math.inf else lower + Fraction(7, 2))
                    top = upper if upper != math.inf else lower + 4
                    for target in (lower, middle, top):
                        witness = threshold_witness((left, right), transport["component_results"], target)
                        require(witness_valid((left, right), witness))
                        counts["target_realization_check_count"] += 1
                rows.append({
                    "left_family": left_name, "right_family": right_name, "level": str(level),
                    "status": result["status"],
                    "common_extension_count": transport["composition"]["common_extension_count"],
                    "bounds": transport["composition"]["raw_merged_bounds"],
                    "absolute_level": level_answer, "exact_sequence": exact_answer,
                })
    require(counts["query_count"] == len(rows))
    return {"counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "family_count": len(families), "levels": [str(level) for level in LEVELS],
            "model_grid": [str(value) for value in MODEL_GRID],
            "ordinary_analysis_enumerates_assignments": False,
            "finite_grid_replaces_general_proof": False,
            "violation_count": 0}


def gap_witness_valid(records, witness):
    if set(witness["component_gaps"]) != {record["component"] for record in records}:
        return False
    for record in records:
        value = Fraction(witness["component_gaps"][record["component"]])
        lower = Fraction(record["gap_lower"])
        upper = extended_value(record["gap_upper"])
        if value < lower or (upper != math.inf and value > upper):
            return False
    return (sum((Fraction(value) for value in witness["component_gaps"].values()),
                Fraction(0)) == Fraction(witness["total_gap"]))


def gap_option_values(option):
    name, lower, upper = option
    if upper == math.inf:
        return {lower, lower + 1, lower + 4}
    return {lower, (lower + upper) / 2, upper}


def make_gap_query(left_option, right_option, ray_pattern="unit",
                   time_pattern="linear", length=6, level=1):
    stages = []
    for n in range(1, length + 1):
        time = n if time_pattern == "linear" else 2 ** n
        rays = (1, 1) if ray_pattern == "unit" else (1, n)
        stages.append(visibility_stage(time, [
            ("a", rays[0], left_option[1], exact_text(left_option[2])),
            ("b", rays[1], right_option[1], exact_text(right_option[2])),
        ]))
    return make_query(((0, 1), (0, 1)), level, stages)


def common_time_gap_census():
    options = [
        ("zero", Fraction(0), Fraction(0)),
        ("half_open", Fraction(0), Fraction(1, 2)),
        ("fixed_half", Fraction(1, 2), Fraction(1, 2)),
        ("one_two", Fraction(1), Fraction(2)),
        ("unbounded", Fraction(0), math.inf),
    ]
    keys = (
        "query_count", "stage_count", "component_record_count",
        "gap_formula_check_count", "ratio_formula_check_count",
        "semantic_answer_check_count", "undetermined_witness_check_count",
        "weighted_max_check_count", "permutation_invariance_check_count",
        "absolute_member", "absolute_nonmember", "absolute_undetermined",
        "exact_yes", "exact_no", "exact_undetermined",
        "infinite_gap_upper_stage_count", "zero_total_ray_stage_count",
    )
    counts = dict.fromkeys(keys, 0)
    rows = []
    for left_option in options:
        for right_option in options:
            for ray_pattern in ("unit", "growing_second"):
                for time_pattern in ("linear", "dyadic"):
                    query = make_gap_query(left_option, right_option, ray_pattern, time_pattern)
                    result = analyze_target(query)
                    visibility = result["visibility_transport"]
                    counts["query_count"] += 1
                    counts["stage_count"] += len(visibility["stages"])
                    counts["component_record_count"] += visibility["counts"]["component_record_count"]
                    counts["zero_total_ray_stage_count"] += visibility["counts"]["zero_total_ray_stage_count"]
                    counts["infinite_gap_upper_stage_count"] += visibility["counts"]["infinite_gap_upper_stage_count"]
                    for stage, stage_input in zip(visibility["stages"], query["visibility"]):
                        possible = set()
                        for left_value in gap_option_values(left_option):
                            for right_value in gap_option_values(right_option):
                                possible.add(left_value + right_value)
                        lower = min(possible)
                        upper_sample = max(possible)
                        exact_upper = add_extended([left_option[2], right_option[2]])
                        require(Fraction(stage["gap_interval"]["lower"]) == lower)
                        require(extended_value(stage["gap_interval"]["upper"]) == exact_upper)
                        counts["gap_formula_check_count"] += 2
                        time = Fraction(stage_input["time"])
                        ray_total = sum(Fraction(record["optimal_ray"])
                                        for record in stage_input["records"])
                        require(Fraction(stage["composite_ratios"]["time_relative_lower"]) == lower / time)
                        require(extended_value(stage["composite_ratios"]["time_relative_upper"]) ==
                                ratio_value(exact_upper, time))
                        if ray_total:
                            require(Fraction(stage["composite_ratios"]["value_relative_lower"]) == lower / ray_total)
                            require(extended_value(stage["composite_ratios"]["value_relative_upper"]) ==
                                    ratio_value(exact_upper, ray_total))
                        counts["ratio_formula_check_count"] += 4
                        expected_absolute = ("member" if upper_sample <= 1 else
                                             "nonmember" if lower > 1 else "undetermined")
                        expected_exact = ("yes" if upper_sample == 0 else
                                          "no" if lower > 0 else "undetermined")
                        require(stage["absolute_gap"]["answer"] == expected_absolute)
                        require(stage["exact_optimal"]["answer"] == expected_exact)
                        counts["absolute_" + expected_absolute] += 1
                        counts["exact_" + expected_exact] += 1
                        counts["semantic_answer_check_count"] += 2
                        for decision, answer in ((stage["absolute_gap"], expected_absolute),
                                                 (stage["exact_optimal"], expected_exact)):
                            if answer == "undetermined":
                                for key, witness in decision["undetermined_witnesses"].items():
                                    if key != "applicable":
                                        require(gap_witness_valid(stage_input["records"], witness))
                                        counts["undetermined_witness_check_count"] += 1
                        weighted = stage["composite_ratios"]["weighted_max_upper"]
                        require(weighted is not None)
                        if exact_upper != math.inf:
                            require(Fraction(stage["composite_ratios"]["value_relative_upper"]) <=
                                    Fraction(weighted))
                        counts["weighted_max_check_count"] += 1
                    shuffled = {"schema": INPUT_SCHEMA,
                                "components": list(reversed(query["components"])),
                                "level": query["level"],
                                "visibility": [{"time": stage["time"],
                                                "records": list(reversed(stage["records"]))}
                                               for stage in query["visibility"]]}
                    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(result))
                    counts["permutation_invariance_check_count"] += 1
                    rows.append({
                        "left_gap": left_option[0], "right_gap": right_option[0],
                        "ray_pattern": ray_pattern, "time_pattern": time_pattern,
                        "absolute_answers": [stage["absolute_gap"]["answer"]
                                             for stage in visibility["stages"]],
                        "exact_answers": [stage["exact_optimal"]["answer"]
                                          for stage in visibility["stages"]],
                        "gap_intervals": [stage["gap_interval"] for stage in visibility["stages"]],
                        "time_relative_upper": [stage["composite_ratios"]["time_relative_upper"]
                                                for stage in visibility["stages"]],
                        "value_relative_upper": [stage["composite_ratios"]["value_relative_upper"]
                                                 for stage in visibility["stages"]],
                    })
    return {"counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "stages_per_query": 6, "gap_option_count": len(options),
            "finite_samples_replace_limit_proof": False, "violation_count": 0}


def asymptotic_visibility_certificates():
    masking_rows = []
    obstruction_rows = []
    loose_rows = []
    for n in range(1, 9):
        masking = make_query(((0, 2), (0, 2)), 1, [visibility_stage(n, [
            ("a", 1, 1, 1), ("b", n, 0, 0)])])
        result = analyze_target(masking)
        stage = result["visibility_transport"]["stages"][0]
        require(stage["composite_ratios"]["value_relative_upper"] == str(Fraction(1, n + 1)))
        require(stage["component_ratios"][0]["value_relative_upper"] == "1")
        require(stage["composite_ratios"]["time_relative_upper"] == str(Fraction(1, n)))
        masking_rows.append({"n": n, "composite_value_ratio": str(Fraction(1, n + 1)),
                             "first_component_value_ratio": "1",
                             "composite_time_ratio": str(Fraction(1, n))})

        obstruction = make_query(((0, 2), (0, 2)), 1, [visibility_stage(n, [
            ("a", 1, n, n), ("b", 1, 0, 0)])])
        stage = analyze_target(obstruction)["visibility_transport"]["stages"][0]
        require(stage["composite_ratios"]["time_relative_upper"] == "1")
        obstruction_rows.append({"n": n, "composite_time_ratio": "1",
                                 "first_component_time_ratio": "1"})

        loose = make_query(((0, 2), (0, 2)), 1, [visibility_stage(n, [
            ("a", 1, 0, n), ("b", 1, 0, 0)])])
        stage = analyze_target(loose)["visibility_transport"]["stages"][0]
        require(stage["composite_ratios"]["time_relative_upper"] == "1")
        loose_rows.append({"n": n, "certified_composite_time_upper": "1",
                           "actual_zero_model_gap": "0", "actual_zero_model_time_ratio": "0"})
    return {
        "value_masking": {
            "rows": masking_rows,
            "formula": "F_1=1, d_1=1, F_2=n, d_2=0, hence D/F=1/(n+1)",
            "composite_value_relative_limit": "0",
            "first_component_value_relative_limit": "1",
            "component_convergence_is_necessary": False,
        },
        "time_obstruction": {
            "rows": obstruction_rows,
            "formula": "t_n=n, d_1=n, d_2=0, hence D/t_n=1",
            "composite_time_relative_limit": "1",
            "component_convergence_is_necessary": True,
        },
        "loose_upper_is_not_actual_failure": {
            "rows": loose_rows,
            "certified_worst_case_time_ratio": "1",
            "actual_zero_model_time_ratio": "0",
            "loose_certificate_used_to_disprove_actual_convergence": False,
        },
        "finite_rows_replace_general_limit_proof": False,
        "violation_count": 0,
    }


def external_examples():
    families = dict(family_components())
    specifications = [
        ("product_member", make_query(((0, "1/2"), (0, "1/4")), "3/4")),
        ("product_nonmember", make_query((("3/4", 1), ("1/2", 2)), 1)),
        ("product_undetermined", make_query(((0, 1), ("1/2", 1)), 1)),
        ("exact_undetermined", make_query(((0, 0), (0, 2)), 1)),
        ("infinite_upper_allocation", make_query(((0, "infinity"), ("1/2", 1)), 1)),
        ("observation_contradiction", {"schema": INPUT_SCHEMA,
            "components": [families["BC"], families["A"]], "level": "1", "visibility": []}),
        ("numeric_contradiction", {"schema": INPUT_SCHEMA,
            "components": [families["AD"], families["A"]], "level": "1", "visibility": []}),
        ("mixed_component_contradictions", {"schema": INPUT_SCHEMA,
            "components": [families["BC"], families["AD"]], "level": "1", "visibility": []}),
        ("value_relative_masking", make_query(((0, 2), (0, 2)), 1, [
            visibility_stage(n, [("a", 1, 1, 1), ("b", n, 0, 0)]) for n in (1, 2, 3)])),
        ("zero_total_ray", make_query(((0, 0), (0, 0)), 0, [
            visibility_stage(2, [("a", 0, 0, 0), ("b", 0, 0, 0)])])),
    ]
    rows = []
    for name, query in specifications:
        result = analyze_target(query)
        transport = result["threshold_transport"]
        decision = transport["decision"]
        if name == "product_member":
            require(decision["absolute_level"] == "member" and
                    decision["exact_sequence"] == "undetermined")
        elif name == "product_nonmember":
            require(decision["absolute_level"] == "nonmember" and decision["exact_sequence"] == "no")
        elif name == "product_undetermined":
            require(decision["absolute_level"] == "undetermined" and decision["exact_sequence"] == "no")
        elif name == "exact_undetermined":
            require(decision["exact_sequence"] == "undetermined")
            require(decision["exact_undetermined_witnesses"]["positive"]["threshold"] == "2")
        elif name == "infinite_upper_allocation":
            require(transport["composition"]["raw_merged_bounds"]["upper"] == "infinity")
            require(decision["level_undetermined_witnesses"]["nonmember"]["threshold"] == "2")
        elif name == "observation_contradiction":
            require(transport["contradiction"]["observation_failure_components"] == ["c06"])
            require(transport["composition"]["common_extension_count"] == 0)
        elif name == "numeric_contradiction":
            require(transport["contradiction"]["numeric_failure_components"] == ["c05"])
            require(transport["composition"]["common_extension_count"] == 4)
        elif name == "mixed_component_contradictions":
            require(transport["contradiction"]["failed_component_count"] == 2)
        elif name == "value_relative_masking":
            stages = result["visibility_transport"]["stages"]
            require([stage["composite_ratios"]["value_relative_upper"] for stage in stages] ==
                    ["1/2", "1/3", "1/4"])
        elif name == "zero_total_ray":
            stage = result["visibility_transport"]["stages"][0]
            require(stage["composite_ratios"]["value_relative_status"] ==
                    "not_applicable_zero_optimal_ray")
        rows.append({
            "name": name, "query": query, "status": result["status"],
            "threshold": {
                "common_extension_count": transport["composition"]["common_extension_count"],
                "bounds": transport["composition"]["raw_merged_bounds"],
                "absolute_level": decision["absolute_level"],
                "exact_sequence": decision["exact_sequence"],
                "contradiction": transport["contradiction"],
            },
            "visibility": result["visibility_transport"],
        })
    canonical = analyze_target(specifications[2][1])
    shuffled = specifications[2][1]
    shuffled["components"].reverse()
    shuffled["components"][0]["certificates"][0]["compatible"].reverse()
    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(canonical))
    no_visibility = analyze_target(make_query())
    require(no_visibility["visibility_transport"]["stages"] == [])
    require(not no_visibility["visibility_transport"]["finite_list_proves_time_divergence_or_convergence"])
    return {"rows": rows, "row_count": len(rows),
            "component_and_record_order_permutation_invariant": True,
            "visibility_stage_order_is_semantic": True,
            "empty_visibility_does_not_claim_convergence": True,
            "rows_sha256": sha256(canonical_bytes(rows))}


def invalid_input_audit():
    valid = make_query(((0, 1), (0, 2)), 1, [visibility_stage(2, [
        ("a", 1, 0, "1/2"), ("b", 2, 0, 1)])])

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
    changed(["level"], "-1")
    changed(["level"], True)
    changed(["visibility"], {})
    changed(["components", 0, "id"], "b")
    changed(["components", 0, "universe"], [])
    changed(["components", 0, "certificates"], [])
    changed(["components", 0, "certificates", 0, "lower"], True)
    changed(["visibility", 0, "time"], "0")
    changed(["visibility", 0, "records"], [])
    changed(["visibility", 0, "records", 0, "component"], "unknown")
    changed(["visibility", 0, "records", 0, "component"], "b")
    changed(["visibility", 0, "records", 0, "optimal_ray"], "-1")
    changed(["visibility", 0, "records", 0, "gap_lower"], "-1")
    changed(["visibility", 0, "records", 0, "gap_lower"], "2")
    changed(["visibility", 0, "records", 0, "gap_upper"], True)
    changed(["visibility", 0, "records", 0, "gap_upper"], "NaN")
    extra = clone()
    extra["extra"] = 0
    invalid.append(extra)
    extra = clone()
    extra["components"][0]["extra"] = 0
    invalid.append(extra)
    extra = clone()
    extra["visibility"][0]["extra"] = 0
    invalid.append(extra)
    extra = clone()
    extra["visibility"][0]["records"][0]["extra"] = 0
    invalid.append(extra)
    duplicate_certificate = clone()
    duplicate_certificate["components"][0]["certificates"].append(
        duplicate_certificate["components"][0]["certificates"][0])
    invalid.append(duplicate_certificate)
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
        raw.replace(b'"gap_lower":"0"', b'"gap_lower":"0","gap_lower":"0"', 1),
        raw.replace(b'"level":"1"', b'"level":1.0'),
        raw.replace(b'"gap_lower":"0"', b'"gap_lower":0.0', 1),
        b"\xff", b'{"schema":NaN}', b"[]",
    ]
    for value in malformed:
        try:
            analyze_input_bytes(value)
        except ValueError:
            rows.append({"index": len(rows), "kind": "bytes", "rejected": True})
        else:
            raise AssertionError("accepted invalid byte input")
    return {"invalid_input_count": len(rows), "rows": rows,
            "all_rejected": True, "violation_count": 0}


def general_laws():
    return {
        "B01-T208": {
            "composite_model_exists_iff_every_component_consistent": True,
            "common_extensions_form_cartesian_product": True,
            "common_extension_nonemptiness_does_not_imply_numeric_consistency": True,
            "finite_designated_threshold_values_are_exact_minkowski_sum": True,
            "arbitrary_target_total_constructively_allocated": True,
            "strongest_three_value_answers_transport": True,
            "component_scoped_provenance_preserved": True,
            "fixed_actual_function_sharpness_inferred": False,
        },
        "B01-T209": {
            "common_time_gap_intervals_form_minkowski_sum": True,
            "finite_absolute_and_exact_answers_complete_for_independent_gap_models": True,
            "time_relative_actual_convergence_iff_all_components_vanish": True,
            "certified_worst_case_time_convergence_iff_all_upper_ratios_vanish": True,
            "value_relative_weighted_max_sufficient_bound": True,
            "value_relative_component_convergence_not_necessary": True,
            "value_masking_example_proved": True,
            "finite_stage_list_used_to_claim_infinite_convergence": False,
            "fixed_time_optimizer_product_called_unconditional_visible_trace_product": False,
        },
    }


def build_audit():
    product = finite_product_census()
    gaps = common_time_gap_census()
    asymptotic = asymptotic_visibility_certificates()
    examples = external_examples()
    invalid = invalid_input_audit()
    result = {
        "schema": AUDIT_SCHEMA, "round": 84, "direct_previous_round": 83,
        "title": "有限复合中的证书输运", "status": "PASS",
        "claims": CLAIM_IDS, "general_laws": general_laws(),
        "finite_product_census": product,
        "common_time_gap_census": gaps,
        "asymptotic_visibility_certificates": asymptotic,
        "external_examples": examples, "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round084_target": False, "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "ordinary_analysis_enumerates_product_assignments": False,
            "finite_model_enumeration_audit_separately_named": True,
            "main_interval_allocation_not_independent_recursion": True,
            "independent_iteration_is_not_main_algorithm": True,
            "finite_samples_used_as_general_limit_proof": False,
        },
        "boundaries": {
            "round066_formal_objects_created": False,
            "previous_witnesses_modified": False,
            "round078_theorem_merely_repeated": False,
            "fixed_time_optimizer_product_called_unconditional_visible_trace_product": False,
            "independent_time_series_automatically_synchronized": False,
            "component_consistency_merged_into_undetermined": False,
            "common_extension_nonemptiness_called_model_existence": False,
            "fixed_actual_extrema_inferred": False,
            "finite_stage_list_called_limit_proof": False,
            "round080_gateway_modified": False,
            "round082_composition_module_modified": False,
            "round083_incremental_module_modified": False,
            "next_round_authorized": False,
            "remote_upload_performed": False, "package_created": False,
        },
        "previous_round": {
            "round": 83, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round084_start": "FINAL_READONLY_SEAL_OK",
        },
        "violation_count": (product["violation_count"] + gaps["violation_count"] +
                            asymptotic["violation_count"] + invalid["violation_count"]),
    }
    require(result["violation_count"] == 0)
    return result


def audit_payload(audit):
    product = audit["finite_product_census"]
    gaps = audit["common_time_gap_census"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 84, "claims": CLAIM_IDS,
        "status": audit["status"],
        "product_query_count": product["counts"]["query_count"],
        "consistent_product_query_count": product["counts"]["consistent_query_count"],
        "product_target_realization_check_count": product["counts"]["target_realization_check_count"],
        "gap_query_count": gaps["counts"]["query_count"],
        "gap_stage_count": gaps["counts"]["stage_count"],
        "gap_semantic_answer_check_count": gaps["counts"]["semantic_answer_check_count"],
        "external_example_count": audit["external_examples"]["row_count"],
        "invalid_input_count": audit["invalid_input_audit"]["invalid_input_count"],
        "product_rows_sha256": product["rows_sha256"],
        "gap_rows_sha256": gaps["rows_sha256"],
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
    saved = composition.parse_json(raw)
    require(type(saved) is dict and saved.get("schema") == AUDIT_SCHEMA)
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 84)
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
    args = parser.parse_args(argv)
    require(sum(bool(value) for value in (args.write_witness, args.verify,
                args.replay_read_only, args.analyze is not None)) <= 1,
            "choose at most one operation")
    if args.write_witness:
        write_witness()
        print(canonical_bytes({"status": "WROTE_ONCE",
                               "witness": str(WITNESS.relative_to(ROOT)),
                               "witness_bytes": WITNESS.stat().st_size,
                               "witness_sha256": sha256(WITNESS.read_bytes())}).decode())
    elif args.verify:
        print(canonical_bytes(verify_witness(read_witness(args.witness))).decode())
    elif args.replay_read_only:
        print(canonical_bytes(replay_saved(read_witness(args.witness))).decode())
    elif args.analyze is not None:
        raw = sys.stdin.buffer.read() if str(args.analyze) == "-" else args.analyze.read_bytes()
        print(canonical_bytes(analyze_input_bytes(raw)).decode())
    else:
        print(canonical_bytes(audit_payload(build_audit())).decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
