"""Branch 01, round 117: complete zero-residual cost-allocation fibers and their extreme points."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys

from typeb.transport import branch01_independent_time_cost_allocation as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-zero-residual-allocation-fiber.json"
INPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-fiber-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-fiber.result.v1"
AUDIT_SCHEMA = "typeb.branch01.zero-residual-allocation-fiber.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T274", "B01-T275"]
PREVIOUS_WITNESS_SHA256 = "5c92e4c234ce13067f7f2dfa6236627307c73c265322f7cd0165c6e83e765bed"

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object
read_witness = lambda: parse_json(WITNESS.read_bytes())
vector_text = previous.vector_text


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def make_query(components=(("fast", 1, 0, ()), ("middle", 1, 0, ()), ("slow", 1, 0, ())),
               times=None, cost=2, component_costs=None,
               cost_exponent=1, candidate_log_powers=()):
    query = previous.make_query(components, times, cost, component_costs,
                                cost_exponent, candidate_log_powers)
    query["schema"] = INPUT_SCHEMA
    return query


def sample_query():
    query = previous.sample_query()
    query["schema"] = INPUT_SCHEMA
    return query


def to_previous_query(query):
    answer = copy.deepcopy(query)
    answer["schema"] = previous.INPUT_SCHEMA
    return answer


def from_previous_query(query):
    answer = copy.deepcopy(query)
    answer["schema"] = INPUT_SCHEMA
    return answer


def normalize_query(query):
    strict_object(query, {"schema", "components", "times", "cost", "component_costs",
                          "candidate_modulus"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    return previous.normalize_query(to_previous_query(query))


def permuted_query(query):
    return previous.permuted_query(query)


def calibrated_query(specification, times, cost=2, component_costs=None):
    return from_previous_query(previous.calibrated_query(specification, times, cost, component_costs))


def constant_specification(names):
    return previous.constant_specification(names)


def _zero_costs(names):
    return {name: Fraction(0) for name in names}


def _cost_rows(names, costs=None, expressions=None):
    return previous._allocation_rows(names, costs, expressions)


def _record_costs(record):
    return {row["component"]: Fraction(row["cost_exact_rational"])
            for row in record["rows"]}


def _simplex_vertex(names, total_cost, active, prefix="simplex"):
    costs = _zero_costs(names)
    costs[active] = total_cost
    require(sum(costs.values(), Fraction(0)) == total_cost, "simplex vertex sum")
    return {"id": f"{prefix}:{active}", "kind": "single_component_simplex_vertex",
            "support": [active], "activation_condition": "true",
            "activation_certified": True, "rows": _cost_rows(names, costs),
            "exact_rational_costs_certified": True,
            "symbolic_formula_certified_without_numeric_inverse": True,
            "numeric_root_finding_used": False, "solver_used": False}


def _single_time_vertex(names, times, total_cost, scalar_time, scalar_expression,
                        active, symbolic):
    if symbolic:
        condition = f"({times[active]})=s"
        activated = None
    else:
        require(times[active] == scalar_time, "single-time extreme point")
        condition = f"({times[active]})=s"
        activated = True
    costs = _zero_costs(names)
    costs[active] = total_cost
    return {"id": f"single:{active}", "kind": "single_component_at_scalar_time",
            "support": [active], "component_time": str(times[active]),
            "activation_condition": condition, "activation_certified": activated,
            "rows": _cost_rows(names, costs),
            "exact_rational_costs_certified": True,
            "activation_requires_symbolic_decision": symbolic,
            "symbolic_formula_certified_without_numeric_inverse": True,
            "numeric_root_finding_used": False, "solver_used": False}


def _cross_time_vertex(names, times, total_cost, scalar_time, scalar_expression,
                       fast, slow, symbolic, strict_interior_guaranteed=False):
    a, b = times[fast], times[slow]
    require(0 < a < b, "ordered cross-time endpoints")
    allocation = previous.two_term_allocation(
        names, times, total_cost, None if symbolic else scalar_time,
        scalar_expression, fast, slow, conditional=symbolic)
    if symbolic:
        activated = (strict_interior_guaranteed and a == min(times[name] for name in names if times[name] > 0)
                     and b == max(times.values()))
        activated = True if activated else None
    else:
        require(a < scalar_time < b, "active cross-time extreme point")
        activated = True
    return {"id": f"pair:{fast},{slow}", "kind": "two_component_strictly_crossing_scalar_time",
            "support": [fast, slow], "fast_time": str(a), "slow_time": str(b),
            "activation_condition": f"({a})<s<({b})",
            "activation_certified": activated,
            "activation_requires_symbolic_decision": symbolic and activated is not True,
            "fast_weight_formula": "x_fast=a*(b-s)/(s*(b-a))",
            "slow_weight_formula": "x_slow=b*(s-a)/(s*(b-a))",
            "rows": allocation["rows"],
            "exact_rational_costs_certified": allocation["exact_rational_costs_certified"],
            "symbolic_formula_certified_without_numeric_inverse": True,
            "numeric_root_finding_used": False, "solver_used": False}


def _strict_interior_extreme_points(names, times, total_cost, scalar_time,
                                    scalar_expression, symbolic,
                                    strict_interior_guaranteed=False):
    positive = [name for name in names if times[name] > 0]
    ordered = sorted(positive, key=lambda name: (times[name], name))
    points = []
    minimum = times[ordered[0]]
    maximum = times[ordered[-1]]
    for name in ordered:
        if ((symbolic and minimum < times[name] < maximum)
                or (not symbolic and times[name] == scalar_time)):
            points.append(_single_time_vertex(
                names, times, total_cost, scalar_time, scalar_expression, name, symbolic))
    for index, fast in enumerate(ordered):
        for slow in ordered[index + 1:]:
            if times[fast] == times[slow]:
                continue
            if symbolic or times[fast] < scalar_time < times[slow]:
                points.append(_cross_time_vertex(
                    names, times, total_cost, scalar_time, scalar_expression,
                    fast, slow, symbolic, strict_interior_guaranteed))
    if not symbolic:
        lower = [name for name in positive if times[name] < scalar_time]
        equal = [name for name in positive if times[name] == scalar_time]
        upper = [name for name in positive if times[name] > scalar_time]
        require(lower and upper, "strict interior has both sides")
        require(len(points) == len(equal) + len(lower) * len(upper),
                "complete strict-interior extreme-point count")
    return points


def _normalized_costs(names, total_cost, costs):
    require(total_cost > 0, "positive total cost for normalized costs")
    answer = {name: costs[name] / total_cost for name in names}
    require(all(value >= 0 for value in answer.values()), "normalized nonnegative")
    require(sum(answer.values(), Fraction(0)) == 1, "normalized sum")
    return answer


def _simplex_decomposition(names, total_cost, costs, vertices):
    normalized = _normalized_costs(names, total_cost, costs)
    by_name = {point["support"][0]: point for point in vertices}
    terms = []
    for name in names:
        if normalized[name] > 0:
            terms.append({"extreme_point_id": by_name[name]["id"],
                          "weight_exact_rational": str(normalized[name])})
    _check_decomposition(names, normalized, vertices, terms)
    return terms


def _check_decomposition(names, normalized, vertices, terms):
    by_id = {point["id"]: point for point in vertices}
    require(set(by_id) == {point["id"] for point in vertices}, "unique extreme ids")
    weights = []
    reconstructed = _zero_costs(names)
    for term in terms:
        point = by_id[term["extreme_point_id"]]
        weight = Fraction(term["weight_exact_rational"])
        require(weight > 0, "positive decomposition weight")
        weights.append(weight)
        point_costs = _record_costs(point)
        for name in names:
            reconstructed[name] += weight * point_costs[name] / sum(
                point_costs.values(), Fraction(0))
    require(sum(weights, Fraction(0)) == 1, "decomposition weights sum")
    require(reconstructed == normalized, "exact extreme-point decomposition")
    return reconstructed


def _greedy_face_decomposition(names, times, total_cost, scalar_time, costs, vertices):
    """Exact extreme-point peeling on faces; no numerical optimization or solver is used."""
    normalized = _normalized_costs(names, total_cost, costs)
    current = dict(normalized)
    factor = Fraction(1)
    terms = []
    for _ in range(len(names) + 1):
        exact = next((point for point in vertices
                      if _normalized_costs(names, total_cost, _record_costs(point)) == current), None)
        if exact is not None:
            terms.append({"extreme_point_id": exact["id"], "weight_exact_rational": str(factor)})
            _check_decomposition(names, normalized, vertices, terms)
            return terms
        support = {name for name in names if current[name] > 0}
        chosen = None
        chosen_normalized = None
        for point in vertices:
            point_normalized = _normalized_costs(names, total_cost, _record_costs(point))
            if all(point_normalized[name] == 0 or current[name] > 0 for name in names):
                chosen, chosen_normalized = point, point_normalized
                break
        require(chosen is not None and support, "a vertex of the current zero-coordinate face")
        lam = min([Fraction(1)] + [current[name] / chosen_normalized[name]
                                   for name in names if chosen_normalized[name] > 0])
        require(0 < lam < 1, "nontrivial face peeling")
        terms.append({"extreme_point_id": chosen["id"],
                      "weight_exact_rational": str(factor * lam)})
        factor *= 1 - lam
        current = {name: (current[name] - lam * chosen_normalized[name]) / (1 - lam)
                   for name in names}
        require(all(value >= 0 for value in current.values()), "peeling nonnegative")
        require(sum(current.values(), Fraction(0)) == 1, "peeling sum")
        raw = sum((current[name] / times[name] for name in names if times[name] > 0), Fraction(0))
        require(raw == 1 / scalar_time, "peeling remains in fiber")
    raise AssertionError("finite support did not terminate in extreme-point peeling")


def _decomposition_certificate(names, times, total_cost, scalar_time, costs,
                               previous_allocation, region, vertices):
    if costs is None:
        return {"status": "actual_allocation_not_specified", "membership": None,
                "terms": None, "term_count": None}
    actual = previous_allocation["actual_allocation"]
    membership = actual["lossless"]
    exact_regions = {"zero_total_single_point", "common_positive_simplex", "common_zero_simplex",
                     "fastest_level_boundary_simplex", "strict_interior"}
    if membership is not True or region not in exact_regions:
        symbolic = membership is None or region not in exact_regions
        return {"status": "symbolic_membership_undecided" if symbolic else "actual_allocation_not_in_fiber",
                "membership": membership, "symbolic_condition": actual.get("symbolic_condition"),
                "terms": None, "term_count": None}
    if total_cost == 0:
        terms = [{"extreme_point_id": vertices[0]["id"], "weight_exact_rational": "1"}]
    elif region in ("common_positive_simplex", "common_zero_simplex", "fastest_level_boundary_simplex"):
        terms = _simplex_decomposition(names, total_cost, costs, vertices)
    else:
        require(region == "strict_interior", region)
        terms = _greedy_face_decomposition(names, times, total_cost, scalar_time, costs, vertices)
    return {"status": "exact_convex_decomposition_certified", "membership": True,
            "actual_support": [name for name in names if costs[name] > 0],
            "terms": terms, "term_count": len(terms),
            "algorithm": "simplex barycentric weights or exact zero-coordinate-face peeling; no solver",
            "exact_rational_weights_certified": True,
            "numeric_optimization_used": False, "solver_used": False}


def _zero_point(names):
    costs = _zero_costs(names)
    return {"id": "zero:unique", "kind": "unique_zero_cost_point", "support": [],
            "activation_condition": "C=0", "activation_certified": True,
            "rows": _cost_rows(names, costs), "exact_rational_costs_certified": True,
            "symbolic_formula_certified_without_numeric_inverse": True,
            "numeric_root_finding_used": False, "solver_used": False}


def _symbolic_boundary_regimes(names, times, total_cost, scalar_expression):
    positive = [name for name in names if times[name] > 0]
    a = min(times[name] for name in positive)
    b = max(times[name] for name in positive)
    fastest = [name for name in positive if times[name] == a]
    boundary_vertices = [_simplex_vertex(names, total_cost, name, "boundary")
                         for name in fastest]
    interior_vertices = _strict_interior_extreme_points(
        names, times, total_cost, None, scalar_expression, True, False)
    return [
        {"name": "below_minimum_positive_time", "activation_condition": f"s<({a})",
         "fiber_empty": True, "affine_dimension": None, "extreme_points": [],
         "extreme_point_count": 0, "uniqueness_boolean_emitted": False,
         "reason": "every finite allocation has T<=C/a<C/s"},
        {"name": "fastest_level_boundary", "activation_condition": f"s=({a})",
         "fiber_empty": False, "affine_dimension": len(fastest) - 1,
         "extreme_points": boundary_vertices, "extreme_point_count": len(fastest),
         "caratheodory_term_bound": len(fastest),
         "support_rule": "nonempty support contained in the fastest positive-time level"},
        {"name": "strict_interior", "activation_condition": f"({a})<s<({b})",
         "fiber_empty": False, "affine_dimension": len(positive) - 2,
         "extreme_point_templates": interior_vertices,
         "extreme_point_count": None,
         "extreme_point_template_count": len(interior_vertices),
         "caratheodory_term_bound": len(positive) - 1,
         "support_rule": "zero-time components vanish; the support either lies at time s or contains times on both strict sides of s",
         "symbolic_inverse_numerically_evaluated": False},
    ]


def fiber_certificate(components, times, total_cost, costs, previous_result):
    names = list(components)
    allocation = previous_result["cost_allocation_realizability"]
    scalarization = previous_result["round115_scalarized_result"]["canonical_common_time"]
    scalar_text = scalarization["value"]
    scalar_time = None if scalar_text is None else Fraction(scalar_text)
    scalar_expression = scalarization["expression"]
    status = allocation["status"]
    positive = [name for name in names if times[name] > 0]
    zero = [name for name in names if times[name] == 0]
    conditional = None
    symbolic_templates = False
    strict_guaranteed = False
    if total_cost == 0:
        require(status == "zero_total_cost", "zero-total previous status")
        region = "zero_total_single_point"
        empty = False
        dimension = 0
        vertices = [_zero_point(names)]
        vertex_count = 1
        bound = 1
        support_rule = "the unique point has empty support"
        decomposition_region = region
    elif status in ("common_positive_all_allocations", "common_zero_all_allocations"):
        region = "common_positive_simplex" if scalar_time > 0 else "common_zero_simplex"
        empty = False
        dimension = len(names) - 1
        vertices = [_simplex_vertex(names, total_cost, name) for name in names]
        vertex_count = len(names)
        bound = len(names)
        support_rule = "every nonempty subset of all components is the support of a fiber point"
        decomposition_region = region
    elif status in ("zero_time_below_min_positive", "zero_time_infeasible_single_positive_level"):
        region = "empty_below_minimum_positive_time"
        empty = True
        dimension = None
        vertices = []
        vertex_count = 0
        bound = None
        support_rule = "no support is feasible; no dimension or uniqueness boolean is assigned to the empty fiber"
        decomposition_region = region
    elif status == "zero_time_boundary_single_level":
        region = "fastest_level_boundary_simplex"
        require(scalar_time is not None and scalar_time > 0, "exact positive boundary")
        fastest = [name for name in positive if times[name] == scalar_time]
        empty = False
        dimension = len(fastest) - 1
        vertices = [_simplex_vertex(names, total_cost, name, "boundary") for name in fastest]
        vertex_count = len(fastest)
        bound = len(fastest)
        support_rule = "a nonempty subset of the fastest positive-time level, and only such a subset, supports a fiber point"
        decomposition_region = region
    elif status in ("all_positive_exact_two_term", "zero_time_interior_exact_two_term"):
        region = "strict_interior"
        require(scalar_time is not None and positive, "exact strict interior")
        empty = False
        dimension = len(positive) - 2
        vertices = _strict_interior_extreme_points(
            names, times, total_cost, scalar_time, scalar_expression, False)
        vertex_count = len(vertices)
        bound = len(positive) - 1
        support_rule = "zero-time components vanish; a nonempty support either lies wholly at time s or contains at least one time strictly below and one strictly above s"
        decomposition_region = region
    elif status == "all_positive_symbolic_two_term":
        region = "strict_interior_symbolic_extreme_templates"
        require(scalar_time is None and positive == names, "all-positive symbolic interior")
        empty = False
        dimension = len(positive) - 2
        strict_guaranteed = True
        symbolic_templates = True
        vertices = _strict_interior_extreme_points(
            names, times, total_cost, None, scalar_expression, True, True)
        vertex_count = len(vertices) if all(point["activation_certified"] is True for point in vertices) else None
        bound = len(positive) - 1
        support_rule = "the strict-interior support rule holds with symbolic comparisons to s left conditional"
        decomposition_region = region
    elif status == "zero_time_symbolic_boundary_condition":
        region = "symbolic_boundary_undecided"
        require(scalar_time is None and positive and zero, "zero-time symbolic boundary")
        empty = None
        dimension = None
        vertices = None
        vertex_count = None
        bound = None
        conditional = _symbolic_boundary_regimes(names, times, total_cost, scalar_expression)
        support_rule = "conditional on s<a, s=a or a<s<b; no numerical comparison of the symbolic inverse is made"
        decomposition_region = region
    else:
        raise AssertionError(f"unclassified round116 status: {status}")
    decomposition = _decomposition_certificate(
        names, times, total_cost, scalar_time, costs, allocation,
        decomposition_region if not symbolic_templates else "symbolic", vertices or [])
    if region == "zero_total_single_point" and decomposition["status"] == "exact_convex_decomposition_certified":
        require(costs == _zero_costs(names), "zero-cost decomposition input")
    certified_active = (None if vertices is None else
                        sum(point["activation_certified"] is True for point in vertices))
    return {
        "region": region, "previous_round116_status": status,
        "normalized_model": "x_alpha=c_alpha/C when C>0; x_alpha>=0, sum_{P}x=1, sum_{P}x/t=1/s, and x=0 at zero times",
        "total_component_count": len(names), "positive_time_component_count": len(positive),
        "zero_time_components": zero, "positive_time_components": positive,
        "scalar_time_exact_rational": scalar_text, "scalar_time_expression": scalar_expression,
        "fiber_empty": empty, "affine_dimension": dimension,
        "affine_dimension_counting_rule": "strict interior uses m-2 with m positive-time components; common and fastest-level simplices use their participating component count minus one; C=0 is one point; empty and globally undecided fibers have null dimension",
        "extreme_points": vertices, "extreme_point_count": vertex_count,
        "extreme_point_template_count": None if vertices is None else len(vertices),
        "certified_active_extreme_point_count": certified_active,
        "extreme_point_classification_status": (
            "complete_conditional_templates" if conditional is not None else
            "complete_symbolic_templates_with_activation_conditions" if symbolic_templates else
            "complete_for_certified_region"),
        "extreme_point_classes": "in strict interior: C*e_i when t_i=s, plus the unique two-term point for every pair t_i<s<t_j; no other extreme points",
        "fiber_is_extreme_point_convex_hull": None if empty is None else True,
        "empty_fiber_convex_hull_convention": "conv(empty)=empty" if empty is True else None,
        "caratheodory_term_bound": bound,
        "caratheodory_rule": "a nonempty d-dimensional fiber point needs at most d+1 extreme points; strict interior therefore needs at most m-1, not necessarily two",
        "support_characterization": support_rule,
        "actual_support": None if costs is None else [name for name in names if costs[name] > 0],
        "actual_allocation_convex_decomposition": decomposition,
        "conditional_regimes": conditional,
        "general_symbolic_inverse_numerically_evaluated": False,
        "numeric_root_finding_used": False, "numeric_minimization_used": False,
        "solver_used": False, "floating_point_used": False,
        "finite_examples_replace_general_proof": False,
    }


def analyze_target(query):
    components, times, cost, costs, delta, lam = normalize_query(query)
    previous_result = previous.analyze_target(to_previous_query(query))
    fiber = fiber_certificate(components, times, cost, costs, previous_result)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "round116_cost_allocated_result": previous_result,
            "zero_residual_allocation_fiber": fiber,
            "round116_result_exactly_embedded": True,
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "mathematical_parameter_scope": "every finite round116 all-real-order independent-time input and every nonnegative exact cost simplex at fixed total cost",
            "machine_exact_parameter_scope": "round116 exact rational syntax; certified rational s gives exact extreme points and decompositions, otherwise conditional exact formulas in symbolic s",
            "finite_query_infers_sequence_limit": False, "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "solver_used": False,
            "general_symbolic_inverse_numerically_evaluated": False,
            "every_fiber_point_claimed_to_be_a_two_term_allocation": False,
            "single_component_scalar_time_extreme_points_omitted": False,
            "empty_fiber_assigned_dimension_or_uniqueness_boolean": False,
            "cost_allocation_identifiable_from_declared_observables_claimed": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _fiber_cases():
    constants3 = constant_specification(("fast", "middle", "slow"))
    return [
        ("standard_three", sample_query(), "strict_interior", 1, 2),
        ("two_component_point", calibrated_query(constant_specification(("a", "b")),
            {"a": 1, "b": 3}, 2), "strict_interior", 0, 1),
        ("common_positive", calibrated_query(constants3,
            {"fast": 2, "middle": 2, "slow": 2}, 2), "common_positive_simplex", 2, 3),
        ("common_zero", calibrated_query(constants3,
            {"fast": 0, "middle": 0, "slow": 0}, 2), "common_zero_simplex", 2, 3),
        ("zero_total", calibrated_query(constant_specification(("zero", "positive")),
            {"zero": 0, "positive": 3}, 0), "zero_total_single_point", 0, 1),
        ("infeasible_multiple_levels", calibrated_query(constants3,
            {"fast": 2, "middle": 0, "slow": 3}, 2), "empty_below_minimum_positive_time", None, 0),
        ("infeasible_single_symbolic_level", calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
            {"decay": 0, "grow": 2, "constant": 2}, 2), "empty_below_minimum_positive_time", None, 0),
        ("boundary_unique", calibrated_query(constants3,
            {"fast": 2, "middle": 0, "slow": 4}, 2), "fastest_level_boundary_simplex", 0, 1),
        ("boundary_duplicate", calibrated_query(constant_specification(("a", "b", "c", "d")),
            {"a": 0, "b": 2, "c": 2, "d": 4}, 2), "fastest_level_boundary_simplex", 1, 2),
        ("zero_interior_two", calibrated_query(constants3,
            {"fast": 2, "middle": 0, "slow": 5}, 21), "strict_interior", 0, 1),
        ("zero_interior_three", calibrated_query(constant_specification(("a", "b", "c", "d")),
            {"a": 0, "b": 1, "c": 2, "d": 3}, 2), "strict_interior", 1, 2),
        ("all_positive_symbolic_two", calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ())), {"decay": 1, "grow": 3}, 2),
         "strict_interior_symbolic_extreme_templates", 0, 1),
        ("all_positive_symbolic_three", calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
            {"decay": 1, "grow": 3, "constant": 5}, 2),
         "strict_interior_symbolic_extreme_templates", 1, None),
        ("zero_time_symbolic_undecided", calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
            {"decay": 0, "grow": 2, "constant": 5}, 2), "symbolic_boundary_undecided", None, None),
    ]


def _check_vertex(query, point):
    components, times, cost, _, _, _ = normalize_query(query)
    certificate = point
    require(certificate["numeric_root_finding_used"] is False and
            certificate["solver_used"] is False, "vertex forbidden steps")
    if not certificate["exact_rational_costs_certified"]:
        return
    costs = _record_costs(point)
    require(set(costs) == set(components), "vertex coverage")
    require(sum(costs.values(), Fraction(0)) == cost, "vertex total")
    scalar = analyze_target(query)["zero_residual_allocation_fiber"]["scalar_time_exact_rational"]
    if scalar is not None and Fraction(scalar) > 0:
        previous._check_exact_allocation(list(components), times, cost, Fraction(scalar), costs)


def fiber_region_dimension_audit():
    rows = []
    for name, query, region, dimension, vertex_count in _fiber_cases():
        result = analyze_target(query)
        fiber = result["zero_residual_allocation_fiber"]
        require(fiber["region"] == region, name)
        require(fiber["affine_dimension"] == dimension, name)
        require(fiber["extreme_point_count"] == vertex_count, name)
        require(fiber["general_symbolic_inverse_numerically_evaluated"] is False, name)
        if fiber["fiber_empty"] is True:
            require(fiber["affine_dimension"] is None and
                    fiber["extreme_points"] == [], name)
            require(result["round116_cost_allocated_result"]["cost_allocation_realizability"]
                    ["unique_lossless_allocation"] is None, name)
        if region == "symbolic_boundary_undecided":
            require(fiber["fiber_empty"] is None and len(fiber["conditional_regimes"]) == 3, name)
        if fiber["extreme_points"] is not None and fiber["scalar_time_exact_rational"] is not None:
            for point in fiber["extreme_points"]:
                _check_vertex(query, point)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "region": region, "dimension": dimension,
                     "extreme_point_count": vertex_count,
                     "extreme_point_template_count": fiber["extreme_point_template_count"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows),
                       "empty_case_count": sum(row["dimension"] is None and
                           row["region"] == "empty_below_minimum_positive_time" for row in rows),
                       "symbolic_case_count": sum("symbolic" in row["region"] for row in rows),
                       "permutation_check_count": len(rows)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def strict_interior_extreme_point_audit():
    cases = [
        ("standard_single_and_pair", sample_query(), 1, 1, 1, 2),
        ("two_equal_scalar_components", calibrated_query(constant_specification(("a", "b", "c", "d")),
            {"a": 1, "b": 2, "c": 2, "d": 3}, 2), 2, 1, 1, 3),
        ("duplicate_lower_and_upper_levels", calibrated_query(constant_specification(("a", "b", "c", "d", "e")),
            {"a": 1, "b": 1, "c": 2, "d": 3, "e": 3}, 2), 1, 2, 2, 5),
        ("two_component_no_scalar_level", calibrated_query(constant_specification(("a", "b")),
            {"a": 1, "b": 3}, 2), 0, 1, 1, 1),
        ("zero_time_two_upper_levels", calibrated_query(constant_specification(("a", "b", "c", "d")),
            {"a": 0, "b": 1, "c": 2, "d": 3}, 2), 0, 1, 2, 2),
    ]
    rows = []
    for name, query, equal_count, lower_count, upper_count, expected in cases:
        result = analyze_target(query)
        fiber = result["zero_residual_allocation_fiber"]
        require(fiber["region"] == "strict_interior", name)
        points = fiber["extreme_points"]
        singles = [point for point in points if point["kind"] == "single_component_at_scalar_time"]
        pairs = [point for point in points if point["kind"] == "two_component_strictly_crossing_scalar_time"]
        require(len(singles) == equal_count and len(pairs) == lower_count * upper_count, name)
        require(len(points) == expected == equal_count + lower_count * upper_count, name)
        require(all(len(point["support"]) <= 2 for point in points), name)
        _, times, _, _, _, _ = normalize_query(query)
        scalar = Fraction(fiber["scalar_time_exact_rational"])
        require(sum(times[name] == scalar for name in times) == equal_count, name)
        require(sum(0 < times[name] < scalar for name in times) == lower_count, name)
        require(sum(times[name] > scalar for name in times) == upper_count, name)
        for point in points:
            _check_vertex(query, point)
        rows.append({"name": name, "single_at_scalar_count": len(singles),
                     "cross_time_pair_count": len(pairs), "extreme_point_count": len(points),
                     "affine_dimension": fiber["affine_dimension"],
                     "caratheodory_term_bound": fiber["caratheodory_term_bound"]})
    standard = analyze_target(sample_query())["zero_residual_allocation_fiber"]
    require([point["id"] for point in standard["extreme_points"]] ==
            ["single:middle", "pair:fast,slow"], "standard both extreme classes")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"strict_interior_case_count": len(rows),
                       "single_component_extreme_count": sum(row["single_at_scalar_count"] for row in rows),
                       "cross_time_extreme_count": sum(row["cross_time_pair_count"] for row in rows)},
            "support_size_at_most_two_proved": True,
            "same_time_two_support_at_scalar_is_not_extreme": True,
            "all_strict_interior_extreme_points_listed": True,
            "violation_count": 0}


def convex_decomposition_support_audit():
    specification = constant_specification(("fast", "middle", "slow"))
    times = {"fast": 1, "middle": 2, "slow": 3}
    duplicate_names = ("a", "b", "c", "d")
    duplicate_times = {"a": 1, "b": 2, "c": 2, "d": 3}
    cases = [
        ("standard_full_support", calibrated_query(specification, times, 2,
            {"fast": "1/3", "middle": "2/3", "slow": 1}), "exact_convex_decomposition_certified", 2),
        ("standard_cross_extreme", calibrated_query(specification, times, 2,
            {"fast": "1/2", "middle": 0, "slow": "3/2"}), "exact_convex_decomposition_certified", 1),
        ("standard_single_extreme", calibrated_query(specification, times, 2,
            {"fast": 0, "middle": 2, "slow": 0}), "exact_convex_decomposition_certified", 1),
        ("duplicate_scalar_full_support", calibrated_query(constant_specification(duplicate_names),
            duplicate_times, 12, {"a": "3/2", "b": 3, "c": 3, "d": "9/2"}),
         "exact_convex_decomposition_certified", 3),
        ("common_positive_barycentric", calibrated_query(specification,
            {"fast": 2, "middle": 2, "slow": 2}, 4,
            {"fast": 1, "middle": 1, "slow": 2}), "exact_convex_decomposition_certified", 3),
        ("common_zero_barycentric", calibrated_query(specification,
            {"fast": 0, "middle": 0, "slow": 0}, 4,
            {"fast": 1, "middle": 1, "slow": 2}), "exact_convex_decomposition_certified", 3),
        ("boundary_level_barycentric", calibrated_query(constant_specification(duplicate_names),
            {"a": 0, "b": 2, "c": 2, "d": 4}, 4,
            {"a": 0, "b": 1, "c": 3, "d": 0}), "exact_convex_decomposition_certified", 2),
        ("zero_total_unique", calibrated_query(constant_specification(("a", "b")),
            {"a": 0, "b": 3}, 0, {"a": 0, "b": 0}), "exact_convex_decomposition_certified", 1),
        ("actual_not_in_fiber", calibrated_query(specification, times, 2,
            {"fast": 0, "middle": 0, "slow": 2}), "actual_allocation_not_in_fiber", None),
        ("symbolic_membership_undecided", calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ())), {"decay": 1, "grow": 3}, 2,
            {"decay": 1, "grow": 1}), "symbolic_membership_undecided", None),
    ]
    rows = []
    for name, query, status, term_count in cases:
        result = analyze_target(query)
        fiber = result["zero_residual_allocation_fiber"]
        decomposition = fiber["actual_allocation_convex_decomposition"]
        require(decomposition["status"] == status and decomposition["term_count"] == term_count, name)
        if status == "exact_convex_decomposition_certified":
            require(decomposition["exact_rational_weights_certified"] is True and
                    decomposition["solver_used"] is False, name)
            require(term_count <= fiber["caratheodory_term_bound"], name)
        rows.append({"name": name, "region": fiber["region"], "status": status,
                     "actual_support": fiber["actual_support"], "term_count": term_count,
                     "terms": decomposition["terms"]})
    standard = rows[0]
    require(standard["terms"] == [
        {"extreme_point_id": "single:middle", "weight_exact_rational": "1/3"},
        {"extreme_point_id": "pair:fast,slow", "weight_exact_rational": "2/3"}], "standard convex decomposition")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows),
                       "certified_decomposition_count": sum(row["status"] ==
                           "exact_convex_decomposition_certified" for row in rows),
                       "nonmember_or_undecided_count": sum(row["status"] !=
                           "exact_convex_decomposition_certified" for row in rows)},
            "standard_identity": "c_B=(2/3)c_A+(1/3)c_M with c_A=(1/2,0,3/2), c_M=(0,2,0), c_B=(1/3,2/3,1)",
            "not_every_point_needs_only_two_extreme_points": True,
            "face_peeling_is_not_a_solver": True,
            "violation_count": 0}


def symbolic_boundary_audit():
    symbolic2 = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ())),
                                 {"decay": 1, "grow": 3}, 2)
    symbolic3 = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()),
                                  ("constant", 1, 0, ())), {"decay": 1, "grow": 3, "constant": 5}, 2)
    deep = calibrated_query((("deep", 3, 1, (-1, -2)), ("grow", 2, -1, ())),
                            {"deep": 1, "grow": 4}, 3)
    zero_symbolic = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()),
                                      ("constant", 1, 0, ())), {"decay": 0, "grow": 2, "constant": 5}, 2)
    zero_single = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()),
                                    ("constant", 1, 0, ())), {"decay": 0, "grow": 2, "constant": 2}, 2)
    cases = [("two_certified_pair", symbolic2), ("three_conditional_templates", symbolic3),
             ("deep_factors_not_numerically_inverted", deep), ("zero_time_three_regimes", zero_symbolic),
             ("zero_time_single_level_empty", zero_single), ("exact_contrast", sample_query())]
    rows = []
    for name, query in cases:
        result = analyze_target(query)
        fiber = result["zero_residual_allocation_fiber"]
        require(fiber["general_symbolic_inverse_numerically_evaluated"] is False and
                result["numeric_root_finding_used"] is False, name)
        points = fiber["extreme_points"] or []
        for point in points:
            require("activation_condition" in point and
                    point["symbolic_formula_certified_without_numeric_inverse"] is True, name)
        if name == "two_certified_pair":
            require(fiber["extreme_point_count"] == 1 and
                    fiber["certified_active_extreme_point_count"] == 1, name)
        if name == "three_conditional_templates":
            require(fiber["extreme_point_count"] is None and
                    fiber["extreme_point_template_count"] == 4 and
                    fiber["certified_active_extreme_point_count"] == 1, name)
        if name == "zero_time_three_regimes":
            regimes = fiber["conditional_regimes"]
            require([regime["name"] for regime in regimes] ==
                    ["below_minimum_positive_time", "fastest_level_boundary", "strict_interior"], name)
            require(regimes[0]["affine_dimension"] is None and regimes[0]["extreme_points"] == [], name)
            require(regimes[1]["affine_dimension"] == 0 and regimes[2]["affine_dimension"] == 0, name)
            require(regimes[2]["extreme_point_template_count"] == 1, name)
        if name == "zero_time_single_level_empty":
            require(fiber["region"] == "empty_below_minimum_positive_time" and
                    fiber["scalar_time_exact_rational"] is None, name)
        rows.append({"name": name, "region": fiber["region"],
                     "scalar_time": fiber["scalar_time_exact_rational"],
                     "dimension": fiber["affine_dimension"],
                     "template_count": fiber["extreme_point_template_count"],
                     "certified_active_count": fiber["certified_active_extreme_point_count"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows), "general_symbolic_case_count": 5},
            "conditional_single_template": "t_i=s gives C*e_i",
            "conditional_pair_template": "t_i<s<t_j gives the two-term formula",
            "undecided_comparisons_converted_to_booleans": False,
            "numeric_root_finding_or_solver_used": False, "violation_count": 0}


def round116_exact_embedding_audit():
    specifications = [
        (("negative", 1, -1, ()),),
        (("negative", 2, "-1/2", (-1,)),),
        (("negative_deep", 3, -2, (0, -2, -1)),),
        (("negative_mixed", 5, -1, (-1, 2, -3)),),
        (("negative", 2, -1, ()), ("zero", 4, 0, ())),
        (("negative", 2, -1, (-1,)), ("decay", 4, 0, (1, -2))),
        (("negative", 2, -1, ()), ("positive", 4, 1, (-1, 2))),
        (("zero_grow", 2, 0, (-1, -2)),),
    ]
    queries = []
    for index, specification in enumerate(specifications):
        names = [row[0] for row in specification]
        common_times = {name: str(Fraction(index, 3)) for name in names}
        queries.append(calibrated_query(specification, common_times, index + 1))
        independent_times = {name: index + position + 1 for position, name in enumerate(names)}
        queries.append(calibrated_query(specification, independent_times, index + 1))
    rows = []
    for index, query in enumerate(queries):
        result = analyze_target(query)
        embedded = previous.analyze_target(to_previous_query(query))
        require(result["round116_cost_allocated_result"] == embedded, index)
        require(result["round116_result_exactly_embedded"] is True, index)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        require(result["previous_witness_sha256"] == PREVIOUS_WITNESS_SHA256, index)
        rows.append({"index": index,
                     "round116_status": embedded["cost_allocation_realizability"]["status"],
                     "fiber_region": result["zero_residual_allocation_fiber"]["region"],
                     "round116_result_sha256": sha256(canonical_bytes(embedded)),
                     "full_output_sha256": sha256(canonical_bytes(result))})
    require(len(rows) == 16, "embedding count")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"round116_full_result_exact_count": len(rows),
                       "permutation_check_count": len(rows)},
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "round116_result_modified": False, "violation_count": 0}


def finite_target_semantics_audit():
    queries = [case[1] for case in _fiber_cases()[:8]]
    rows, checks = [], 0
    for index, query in enumerate(queries):
        result = analyze_target(query)
        fiber = result["zero_residual_allocation_fiber"]
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, index)
        require(result["finite_query_infers_sequence_limit"] is False and
                result["finite_stage_or_grid_limit_inference_used"] is False, index)
        require(result["numeric_root_finding_used"] is False and result["solver_used"] is False, index)
        require(result["every_fiber_point_claimed_to_be_a_two_term_allocation"] is False, index)
        require(result["single_component_scalar_time_extreme_points_omitted"] is False, index)
        require(result["empty_fiber_assigned_dimension_or_uniqueness_boolean"] is False, index)
        require(result["cost_allocation_identifiable_from_declared_observables_claimed"] is False, index)
        require(fiber["finite_examples_replace_general_proof"] is False, index)
        require(fiber["general_symbolic_inverse_numerically_evaluated"] is False, index)
        require(fiber["fiber_is_extreme_point_convex_hull"] in (True, None), index)
        checks += 10
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        rows.append({"index": index, "region": fiber["region"],
                     "dimension": fiber["affine_dimension"],
                     "extreme_point_count": fiber["extreme_point_count"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "semantic_field_check_count": checks,
                       "permutation_check_count": len(rows)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def failure_classification_audit():
    preserved = ["duplicate JSON keys", "nonfinite JSON constants", "floats and decimal text",
                 "nonpositive amplitudes", "negative independent time or cost", "incomplete time or cost coverage",
                 "component costs not summing to total cost", "nonfinite component lists"]
    refined = ["complete zero-residual fiber region classification including empty and common-time simplices",
               "affine dimension by participating positive-time components rather than total components",
               "strict-interior extreme support has at most two components",
               "single-component extreme points at every t_i=s",
               "unique two-component extreme point for every t_i<s<t_j",
               "extreme-point completeness and finite convex-hull decomposition",
               "Caratheodory bound m-1 in strict interior rather than a universal two-term claim",
               "support either at the scalar-time level or strictly crossing it",
               "conditional symbolic templates without numerical comparison of s",
               "round116 existence construction uniqueness and nonidentifiability results exactly embedded"]
    forbidden = ["numerical root finding for H^(-1)(F)", "solver-derived extreme points or decompositions",
                 "reading the saved target to infer formulas", "using a finite grid as a general proof",
                 "omitting single-component extreme points at t_i=s",
                 "claiming every strict-interior point is itself a two-term allocation",
                 "counting zero-time components in the strict-interior dimension",
                 "assigning an affine dimension or uniqueness boolean to an empty fiber",
                 "treating symbolic template count as certified active extreme-point count",
                 "forcing an undecided symbolic comparison with s to true or false",
                 "dropping duplicate time levels or multiple components at one time level",
                 "calling exact face peeling a numerical optimization or solver",
                 "claiming Caratheodory permits only two extreme points in every fiber",
                 "treating dual-route closure PASS as a substitute for mathematical proof",
                 "overwriting round112 through round116 witnesses reports or claims",
                 "starting round118 automatically after this round"]
    return {"preserved": preserved, "requires_fiber_proof": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def external_examples():
    specifications = [
        (("negative", 1, -1, ()),),
        (("negative", 2, "-1/2", (-1,)),),
        (("negative_deep", 3, -2, (0, -2, -1)),),
        (("negative_mixed", 5, -1, (-1, 2, -3)),),
        (("negative", 2, -1, ()), ("zero", 4, 0, ())),
        (("negative", 2, -1, (-1,)), ("decay", 4, 0, (1, -2))),
        (("negative", 2, -1, ()), ("positive", 4, 1, (-1, 2))),
        (("zero_grow", 3, 0, (-1, -2)), ("positive", 4, 2, (1,))),
        (("zero", 1, 0, ()),),
        (("zero_grow", 2, 0, (-1, -2)),),
        (("zero_decay", 2, 0, (0, 1, -3)),),
        (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
    ]
    rows, checks = [], 0
    for index, specification in enumerate(specifications):
        names = [row[0] for row in specification]
        times = {name: index + 2 * position for position, name in enumerate(names)}
        query = calibrated_query(specification, times, index)
        result = analyze_target(query)
        round116 = result["round116_cost_allocated_result"]
        base = round116["round115_scalarized_result"]
        fiber = result["zero_residual_allocation_fiber"]
        require(base["calibration_certificate"]["classification"] == "calibrated", index)
        require(base["canonical_common_time"]["numeric_inverse_or_root_finding_used"] is False, index)
        require(base["asymptotic_transfer"]["numeric_root_finding_used"] is False, index)
        require(result["finite_stage_or_grid_limit_inference_used"] is False, index)
        require(result["numeric_root_finding_used"] is False and result["solver_used"] is False, index)
        require(fiber["numeric_root_finding_used"] is False and fiber["solver_used"] is False, index)
        require(fiber["general_symbolic_inverse_numerically_evaluated"] is False, index)
        require(fiber["fiber_empty"] in (True, False, None), index)
        checks += 8
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        checks += 1
        rows.append({"index": index, "regime": base["unified_regime"],
                     "round116_status": round116["cost_allocation_realizability"]["status"],
                     "fiber_region": fiber["region"], "dimension": fiber["affine_dimension"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": checks},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


_MISSING = object()


def alter(query, path, value=_MISSING, delete=False):
    result = copy.deepcopy(query)
    target = result
    for key in path[:-1]:
        target = target[key]
    if delete:
        del target[path[-1]]
    else:
        target[path[-1]] = value
    return result


def invalid_input_audit():
    sample = sample_query()
    power_sample = copy.deepcopy(sample)
    power_sample["components"][0]["log_powers"] = [-1]
    cases = []

    def add(name, value):
        cases.append((name, value))

    add("query_null", None)
    add("query_list", [])
    for key in ("schema", "components", "times", "cost", "component_costs", "candidate_modulus"):
        add("missing_" + key, alter(sample, (key,), delete=True))
    add("extra_query_field", alter(sample, ("extra",), 1))
    add("wrong_schema", alter(sample, ("schema",), previous.INPUT_SCHEMA))
    add("schema_int", alter(sample, ("schema",), 1))
    add("components_object", alter(sample, ("components",), {}))
    add("components_empty", alter(sample, ("components",), []))
    add("components_string", alter(sample, ("components",), "x"))
    add("component_null", alter(sample, ("components", 0), None))
    for key in ("component", "amplitude", "order", "log_powers"):
        add("missing_component_" + key, alter(sample, ("components", 0, key), delete=True))
    add("extra_component_field", alter(sample, ("components", 0, "extra"), 1))
    add("component_empty", alter(sample, ("components", 0, "component"), ""))
    add("component_int", alter(sample, ("components", 0, "component"), 1))
    duplicate = copy.deepcopy(sample)
    duplicate["components"][1]["component"] = duplicate["components"][0]["component"]
    add("duplicate_component", duplicate)
    for key in ("amplitude", "order"):
        for tag, value in (("null", None), ("bool", True), ("float", 1.0), ("list", []),
                           ("decimal", "0.5"), ("empty", ""), ("space", " 1"),
                           ("leading_zero", "01"), ("nan", "NaN")):
            add(key + "_" + tag, alter(sample, ("components", 0, key), value))
    for tag, value in (("zero", 0), ("negative", -1), ("negative_text", "-1/2")):
        add("amplitude_" + tag, alter(sample, ("components", 0, "amplitude"), value))
    for tag, value in (("double_sign", "--1"), ("mixed_sign", "+-1"), ("internal_space", "- 1"),
                       ("negative_leading_zero", "-01"), ("slash_zero", "1/0")):
        add("order_" + tag, alter(sample, ("components", 0, "order"), value))
    add("component_powers_object", alter(sample, ("components", 0, "log_powers"), {}))
    add("component_powers_string", alter(sample, ("components", 0, "log_powers"), "1"))
    for tag, value in (("null", None), ("bool", False), ("float", 0.0), ("list", []),
                       ("decimal", "-0.5"), ("empty", ""), ("slash_zero", "1/0")):
        add("component_power_" + tag, alter(power_sample, ("components", 0, "log_powers", 0), value))
    for tag, value in (("null", None), ("object", {}), ("string", "x"), ("empty", [])):
        add("times_" + tag, alter(sample, ("times",), value))
    add("time_row_null", alter(sample, ("times", 0), None))
    for key in ("component", "time"):
        add("missing_time_" + key, alter(sample, ("times", 0, key), delete=True))
    add("extra_time_field", alter(sample, ("times", 0, "extra"), 1))
    add("time_component_unknown", alter(sample, ("times", 0, "component"), "unknown"))
    duplicate_time = copy.deepcopy(sample)
    duplicate_time["times"][1]["component"] = duplicate_time["times"][0]["component"]
    add("time_component_duplicate", duplicate_time)
    missing_time = copy.deepcopy(sample)
    missing_time["times"].pop()
    add("time_coverage_incomplete", missing_time)
    for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("negative", -1),
                       ("negative_text", "-1/2"), ("decimal", "0.5"), ("list", []),
                       ("empty", ""), ("space", " 1"), ("leading_zero", "01"), ("slash_zero", "1/0")):
        add("time_" + tag, alter(sample, ("times", 0, "time"), value))
    for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("negative", -1),
                       ("negative_text", "-1/2"), ("decimal", "0.5"), ("list", [])):
        add("cost_" + tag, alter(sample, ("cost",), value))
    for tag, value in (("object", {}), ("string", "x"), ("empty", [])):
        add("component_costs_" + tag, alter(sample, ("component_costs",), value))
    add("component_cost_row_null", alter(sample, ("component_costs", 0), None))
    for key in ("component", "cost"):
        add("missing_component_cost_" + key, alter(sample, ("component_costs", 0, key), delete=True))
    add("extra_component_cost_field", alter(sample, ("component_costs", 0, "extra"), 1))
    add("component_cost_unknown", alter(sample, ("component_costs", 0, "component"), "unknown"))
    duplicate_cost = copy.deepcopy(sample)
    duplicate_cost["component_costs"][1]["component"] = duplicate_cost["component_costs"][0]["component"]
    add("component_cost_duplicate", duplicate_cost)
    missing_cost = copy.deepcopy(sample)
    missing_cost["component_costs"].pop()
    add("component_cost_coverage_incomplete", missing_cost)
    add("component_cost_sum_mismatch", alter(sample, ("component_costs", 0, "cost"), 2))
    for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("negative", -1),
                       ("negative_text", "-1/2"), ("decimal", "0.5"), ("list", []),
                       ("empty", ""), ("leading_zero", "01"), ("slash_zero", "1/0")):
        add("component_cost_" + tag, alter(sample, ("component_costs", 0, "cost"), value))
    add("candidate_null", alter(sample, ("candidate_modulus",), None))
    for key in ("cost_exponent", "log_powers"):
        add("missing_candidate_" + key, alter(sample, ("candidate_modulus", key), delete=True))
    add("extra_candidate_field", alter(sample, ("candidate_modulus", "extra"), 1))
    for tag, value in (("zero", 0), ("negative", -1), ("null", None), ("bool", True),
                       ("float", 1.0), ("decimal", "1.0"), ("empty", "")):
        add("candidate_delta_" + tag, alter(sample, ("candidate_modulus", "cost_exponent"), value))
    add("candidate_powers_object", alter(sample, ("candidate_modulus", "log_powers"), {}))
    for tag, value in (("null", None), ("bool", True), ("float", 0.0),
                       ("decimal", "0.5"), ("list", []), ("slash_zero", "1/0")):
        add("candidate_power_" + tag, alter(sample, ("candidate_modulus", "log_powers"), [value]))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
        except (ValueError, KeyError, IndexError, TypeError):
            rows.append({"name": name, "rejected": True})
        else:
            rows.append({"name": name, "rejected": False})
    raw_cases = [
        ("invalid_utf8", b"\xff"), ("json_duplicate", b'{"schema":1,"schema":2}'),
        ("json_nan", b'{"x":NaN}'), ("json_infinity", b'{"x":Infinity}'),
        ("json_float", b'{"x":1.0}'), ("json_trailing", b'{}x'),
    ]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
        except (ValueError, UnicodeDecodeError, json.JSONDecodeError):
            rows.append({"name": name, "rejected": True})
        else:
            rows.append({"name": name, "rejected": False})
    require(all(row["rejected"] for row in rows), "all invalid inputs rejected")
    require(len(rows) == len({row["name"] for row in rows}), "unique invalid names")
    accepted_orders = []
    for value in (-1, "-1/2", 0, "2/3", "+1", "-0"):
        query = make_query(components=(("component", 1, value, ()),), times={"component": 1})
        result = analyze_target(query)["round116_cost_allocated_result"]["round115_scalarized_result"]
        accepted_orders.append({"input": str(value), "normalized": result["components"][0]["order"]})
    accepted_times = []
    for value in (0, "-0", "+0", "1/2", 2, "+3/2"):
        query = make_query(components=(("component", 1, 0, ()),), times={"component": value})
        result = analyze_target(query)["round116_cost_allocated_result"]["round115_scalarized_result"]
        accepted_times.append({"input": str(value), "normalized": result["components"][0]["independent_time"]})
    unspecified = alter(sample, ("component_costs",), None)
    require(analyze_target(unspecified)["round116_cost_allocated_result"]["round115_scalarized_result"]
            ["independent_time_modulus"]["status"] == "cost_allocation_not_specified", "optional component costs")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "invalid_case_count": len(rows),
            "all_invalid_cases_rejected": True, "violation_count": 0,
            "accepted_order_syntax": accepted_orders, "accepted_time_syntax": accepted_times,
            "zero_order_itself_rejected": False, "negative_order_rejected": False,
            "zero_time_itself_rejected": False, "component_costs_may_be_unspecified": True,
            "signed_powers_rejected": False, "float_and_decimal_text_rejected": True,
            "legacy_round116_schema_accepted_by_round117": False}


def build_audit():
    regions = fiber_region_dimension_audit()
    extremes = strict_interior_extreme_point_audit()
    decompositions = convex_decomposition_support_audit()
    symbolic = symbolic_boundary_audit()
    embedding = round116_exact_embedding_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = [regions, extremes, decompositions, symbolic, embedding, finite,
                failures, external, invalid]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    fiber = sample["zero_residual_allocation_fiber"]
    require(sample["schema"] == OUTPUT_SCHEMA and sample["claim_ids"] == CLAIM_IDS, "sample identity")
    require(fiber["region"] == "strict_interior" and fiber["affine_dimension"] == 1, "sample dimension")
    require(fiber["extreme_point_count"] == 2 and fiber["caratheodory_term_bound"] == 2, "sample extremes")
    require(fiber["actual_allocation_convex_decomposition"]["terms"] == [
        {"extreme_point_id": "single:middle", "weight_exact_rational": "1/3"},
        {"extreme_point_id": "pair:fast,slow", "weight_exact_rational": "2/3"}], "sample decomposition")
    require(regions["counts"] == {"case_count": 14, "empty_case_count": 2,
                                 "symbolic_case_count": 3, "permutation_check_count": 14}, "region counts")
    require(extremes["counts"]["strict_interior_case_count"] == 5, "extreme count")
    require(decompositions["counts"]["case_count"] == 10, "decomposition count")
    require(symbolic["counts"] == {"case_count": 6, "general_symbolic_case_count": 5}, "symbolic counts")
    require(embedding["counts"] == {"round116_full_result_exact_count": 16,
                                    "permutation_check_count": 16}, "embedding counts")
    require(invalid["invalid_case_count"] == 132 and invalid["all_invalid_cases_rejected"] is True,
            "invalid count")
    return {"schema": AUDIT_SCHEMA, "branch": "branch01", "round": 117,
            "claim_ids": CLAIM_IDS, "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "sample_analysis": sample,
            "theorem_certificate": {
                "model": "the zero-residual cost-allocation fiber is the nonnegative fixed-total-cost simplex intersected with the reciprocal-time hyperplane; zero-time components vanish whenever C>0 and s>0",
                "regions": "C=0 gives one point; common positive or common zero time gives the full cost simplex; s<t_min_positive gives the empty fiber; s=t_min_positive gives the fastest-level simplex; strict interior has affine dimension m-2",
                "strict_interior_extreme_points": "all C*e_i with t_i=s and all unique cross-time two-term allocations with t_i<s<t_j, and no others; duplicate components and time levels are counted separately",
                "completeness_proof": "the two equality rows have rank two in strict interior, so an extreme point has support size at most two; support two must have independent columns and strictly cross s; every listed candidate is extreme by support and uniqueness on that support",
                "convex_hull": "the compact convex fiber is the convex hull of exactly the listed extreme points; Caratheodory gives at most d+1 terms, hence at most m-1 in strict interior",
                "support": "a nonempty support is feasible exactly when it lies at time s or strictly crosses s, with zero-time components excluded; exact face peeling certifies selected rational decompositions without a solver",
                "symbolic_boundary": "all-positive noncommon input is strictly interior without evaluating s; zero-time general symbolic inputs retain s<a, s=a and a<s<b regimes and conditional extreme templates; template counts are not active counts",
                "standard_example": "times (1,2,3), C=2, s=2 give a one-dimensional fiber with c_M=(0,2,0) and c_A=(1/2,0,3/2), and c_B=(1/3,2/3,1)=(2/3)c_A+(1/3)c_M",
                "round116_relation": "the full round116 result is embedded unchanged; this round classifies the entire fiber rather than merely existence, selected constructions or uniqueness",
                "scope": "finite round116 all-real-order components and exact nonnegative cost simplices; no numerical inversion, floating point, solver or finite-grid general proof"},
            "fiber_region_dimension_audit": regions,
            "strict_interior_extreme_point_audit": extremes,
            "convex_decomposition_support_audit": decompositions,
            "symbolic_boundary_audit": symbolic,
            "round116_exact_embedding_audit": embedding,
            "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures, "external_examples": external,
            "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_fiber_proof": failures["requires_fiber_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "construction": {
                "main_uses_round116_for_the_entire_cost_allocated_core": True,
                "round116_result_embedded_without_modification": True,
                "extreme_point_audit_separately_named": True,
                "finite_target_audit_separately_named": True,
                "face_decomposition_audit_separately_named": True,
                "reads_saved_round116_target_for_formula": False, "reads_saved_round117_target": False,
                "solver_used": False, "numeric_root_finding_used": False,
                "numeric_minimization_used": False, "floating_point_used": False,
                "general_symbolic_inverse_numerically_evaluated": False,
                "round112_through_round116_write_witness_entry_called": False},
            "boundaries": {
                "complete_zero_residual_fiber_region_classification_proved": True,
                "strict_interior_affine_dimension_m_minus_two_proved": True,
                "common_and_fastest_level_simplex_dimensions_proved": True,
                "strict_interior_extreme_support_at_most_two_proved": True,
                "single_component_scalar_time_extreme_points_included": True,
                "cross_time_two_component_extreme_points_included": True,
                "strict_interior_extreme_point_completeness_proved": True,
                "fiber_extreme_point_convex_hull_proved": True,
                "caratheodory_m_minus_one_bound_stated": True,
                "support_structure_classified": True,
                "general_symbolic_boundaries_kept_conditional": True,
                "round116_result_exactly_embedded": True,
                "all_fiber_points_claimed_to_be_two_term_allocations": False,
                "single_component_extreme_points_omitted": False,
                "zero_time_components_counted_in_strict_interior_dimension": False,
                "empty_fiber_assigned_dimension_or_uniqueness_boolean": False,
                "symbolic_template_count_equated_with_active_count": False,
                "symbolic_boundary_numerically_decided": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_minimization_or_solver_used": False,
                "dual_route_closure_interpreted_as_complete_mathematical_correctness": False,
                "infinite_component_families_covered": False, "infinite_depth_components_covered": False,
                "old_17_regions_projection_tower_or_fibers_covered": False,
                "round112_through_round116_witness_or_reports_overwritten": False,
                "round066_formal_objects_created": False,
                "round112_formal_objects_created": True, "round113_formal_objects_created": True,
                "round114_formal_objects_created": True, "round115_formal_objects_created": True,
                "round116_formal_objects_created": True, "round117_formal_objects_created": True,
                "round118_formal_objects_created": False,
                "NO_GIT_METADATA": "local commit not performed"},
            "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL"}


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    require(audit["status"] == "PASS" and audit["violation_count"] == 0, "audit must pass")
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))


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
    if args.write_witness:
        write_witness(audit)
        sys.stdout.buffer.write(canonical_bytes({"status": "WROTE_ONCE", "path": path_label(WITNESS),
            "bytes": WITNESS.stat().st_size, "sha256": sha256(WITNESS.read_bytes())}) + b"\n")
    else:
        sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
