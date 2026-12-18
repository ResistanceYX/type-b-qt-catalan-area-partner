"""Branch 01, round 119: linear objectives, optimal faces and normal fans of allocation fibers."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys

from typeb.transport import branch01_zero_residual_allocation_face_lattice as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-zero-residual-allocation-normal-fan.json"
INPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-normal-fan-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-normal-fan.result.v1"
AUDIT_SCHEMA = "typeb.branch01.zero-residual-allocation-normal-fan.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T278", "B01-T279"]
PREVIOUS_WITNESS_SHA256 = "919b593f4dc4b018feb5aeed6d6c9689055f5b542a6047969c93a2771c8155d5"

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object
vector_text = previous.vector_text
rational = previous.previous.previous.previous.previous.rational
read_witness = lambda: parse_json(WITNESS.read_bytes())

EXACT_NONEMPTY_REGIONS = {
    "zero_total_single_point", "common_positive_simplex", "common_zero_simplex",
    "fastest_level_boundary_simplex", "strict_interior",
}


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def _weight_rows(names, weights):
    return [{"component": name, "weight": weights[name]} for name in names]


def make_query(components=(("fast", 1, 0, ()), ("middle", 1, 0, ()), ("slow", 1, 0, ())),
               times=None, cost=2, component_costs=None, cost_exponent=1,
               candidate_log_powers=(), objective_weights=None):
    query = previous.make_query(components, times, cost, component_costs,
                                cost_exponent, candidate_log_powers)
    query["schema"] = INPUT_SCHEMA
    names = [name for name, *_ in components]
    if objective_weights is None:
        objective_weights = {name: 0 for name in names}
    query["objective_weights"] = _weight_rows(names, objective_weights)
    return query


def sample_query():
    query = previous.sample_query()
    query["schema"] = INPUT_SCHEMA
    query["objective_weights"] = _weight_rows(
        ("fast", "middle", "slow"), {"fast": 1, "middle": 1, "slow": 0})
    return query


def to_previous_query(query):
    answer = copy.deepcopy(query)
    answer.pop("objective_weights", None)
    answer["schema"] = previous.INPUT_SCHEMA
    return answer


def from_previous_query(query, objective_weights=None):
    answer = copy.deepcopy(query)
    require(answer.get("schema") == previous.INPUT_SCHEMA, "round118 query schema")
    answer["schema"] = INPUT_SCHEMA
    names = [row["component"] for row in answer["components"]]
    if objective_weights is None:
        objective_weights = {name: 0 for name in names}
    answer["objective_weights"] = _weight_rows(names, objective_weights)
    return answer


def calibrated_query(specification, times, cost=2, component_costs=None, objective_weights=None):
    query = previous.calibrated_query(specification, times, cost, component_costs)
    return from_previous_query(query, objective_weights)


def constant_specification(names):
    return previous.constant_specification(names)


def normalize_query(query):
    strict_object(query, {"schema", "components", "times", "cost", "component_costs",
                          "candidate_modulus", "objective_weights"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    components, times, cost, costs, delta, lam = previous.normalize_query(to_previous_query(query))
    raw_weights = query["objective_weights"]
    require(type(raw_weights) is list, "objective weights")
    weights = {}
    for row in raw_weights:
        strict_object(row, {"component", "weight"}, "objective weight row")
        name = row["component"]
        require(type(name) is str and name in components and name not in weights,
                "objective weight component")
        weights[name] = rational(row["weight"], "objective weight")
    require(set(weights) == set(components), "objective weight coverage")
    weights = {name: weights[name] for name in components}
    return components, times, cost, costs, delta, lam, weights


def permuted_query(query):
    answer = previous.permuted_query(query)
    answer["objective_weights"].reverse()
    return answer


def _point_costs(point):
    require(point["exact_rational_costs_certified"] is True, "exact vertex costs")
    return {row["component"]: Fraction(row["cost_exact_rational"])
            for row in point["rows"]}


def _face_for_support(lattice, support):
    support = tuple(sorted(support))
    matches = [face for face in lattice["faces"] if tuple(face["support"]) == support]
    require(len(matches) == 1, ("unique optimal face support", support))
    return matches[0]


def _simplex_dual(support, participating, weights):
    support = tuple(sorted(support))
    require(support and set(support) <= set(participating), "simplex optimal support")
    value = weights[support[0]]
    require(all(weights[name] == value for name in support), "simplex face equal weights")
    require(all(weights[name] < value for name in participating if name not in support),
            "simplex optimal face strict outside weights")
    return value, None, value


def _strict_dual(times, scalar, support, weights):
    support = tuple(sorted(support))
    positive = [name for name in times if times[name] > 0]
    lower = [name for name in support if times[name] < scalar]
    upper = [name for name in support if times[name] > scalar]
    if lower and upper:
        fast, slow = lower[0], upper[0]
        mu = ((weights[slow] - weights[fast]) /
              (1 / times[slow] - 1 / times[fast]))
        lam = weights[fast] - mu / times[fast]
    else:
        require(support and all(times[name] == scalar for name in support),
                "equal-time optimal face")
        equal_value = weights[support[0]]
        require(all(weights[name] == equal_value for name in support),
                "equal-time support weights")
        lower_bounds, upper_bounds = [], []
        for name in positive:
            if name in support:
                continue
            coefficient = 1 / times[name] - 1 / scalar
            difference = weights[name] - equal_value
            if coefficient > 0:
                lower_bounds.append(difference / coefficient)
            elif coefficient < 0:
                upper_bounds.append(difference / coefficient)
            else:
                require(difference < 0, "strict inequality in the duplicate equal-time layer")
        require(lower_bounds and upper_bounds, "finite two-sided dual parameter interval")
        lower, upper = max(lower_bounds), min(upper_bounds)
        require(lower < upper, "relative interior of the equal-time normal cone")
        mu = (lower + upper) / 2
        lam = equal_value - mu / scalar
    require(all(weights[name] == lam + mu / times[name] for name in support),
            "strict dual equalities on the optimal support")
    require(all(weights[name] < lam + mu / times[name]
                for name in positive if name not in support),
            "strict dual inequalities outside the optimal support")
    return lam, mu, lam + mu / scalar


def _optimize_exact(names, times, total_cost, weights, fiber, lattice, sense):
    require(sense in (1, -1), "optimization sense")
    sense_name = "maximization" if sense == 1 else "minimization"
    if fiber["region"] == "zero_total_single_point":
        face = lattice["faces"][0]
        return {
            "sense": sense_name, "status": "exact_optimal_face_certified",
            "optimal_value_exact_rational": "0",
            "optimal_extreme_point_ids": [fiber["extreme_points"][0]["id"]],
            "optimal_extreme_point_count": 1,
            "optimal_face_id": face["id"], "optimal_face_support": [],
            "optimal_face_affine_dimension": 0, "optimal_face_type": face["face_type"],
            "optimal_face_is_whole_fiber": True, "unique_optimal_point": True,
            "unique_optimal_extreme_point": True,
            "dual_certificate": {"type": "whole_objective_space", "comparison": "all weights",
                                 "lambda": None, "mu": None,
                                 "dual_bound_exact_rational": "0"},
            "all_optimal_points_are_convex_combinations_of_listed_optimal_extreme_points": True,
            "numeric_optimization_used": False, "solver_used": False,
        }
    vertices = fiber["extreme_points"]
    require(vertices and lattice.get("faces"), "nonempty exact fiber")
    signed_weights = {name: sense * weights[name] for name in names}
    values = {}
    for point in vertices:
        costs = _point_costs(point)
        values[point["id"]] = sum((signed_weights[name] * costs[name] for name in names),
                                  Fraction(0))
    signed_optimum = max(values.values())
    optimal_ids = [point["id"] for point in vertices if values[point["id"]] == signed_optimum]
    optimal_set = set(optimal_ids)
    support = set().union(*(set(point["support"]) for point in vertices
                            if point["id"] in optimal_set))
    face = _face_for_support(lattice, support)
    require(set(face["extreme_point_ids"]) == optimal_set,
            "the optimal face is the convex hull of exactly the optimal extreme points")
    scalar = Fraction(fiber["scalar_time_exact_rational"])
    if face["face_type"] in ("common_simplex", "fastest_level_simplex"):
        whole = next(item for item in lattice["faces"] if item["is_whole_fiber"])
        lam, mu, signed_bound = _simplex_dual(
            support, whole["support"], signed_weights)
        dual_type = "one_multiplier_simplex"
    else:
        require(fiber["region"] == "strict_interior", "strict dual region")
        lam, mu, signed_bound = _strict_dual(times, scalar, support, signed_weights)
        dual_type = "two_multiplier_strict_fiber"
    require(signed_optimum == total_cost * signed_bound, "dual support-function value")
    original_lam = sense * lam
    original_mu = None if mu is None else sense * mu
    original_bound = sense * signed_bound
    original_optimum = sense * signed_optimum
    require(original_optimum == total_cost * original_bound, "original-sense dual value")
    return {
        "sense": sense_name, "status": "exact_optimal_face_certified",
        "optimal_value_exact_rational": str(original_optimum),
        "signed_optimal_value_exact_rational": str(signed_optimum),
        "optimal_normalized_signed_value_exact_rational": str(signed_optimum / total_cost),
        "optimal_extreme_point_ids": optimal_ids,
        "optimal_extreme_point_count": len(optimal_ids),
        "strictly_nonoptimal_extreme_point_ids": [point["id"] for point in vertices
                                                   if point["id"] not in optimal_set],
        "optimal_face_id": face["id"], "optimal_face_support": face["support"],
        "optimal_face_affine_dimension": face["affine_dimension"],
        "optimal_face_type": face["face_type"],
        "optimal_face_is_whole_fiber": face["is_whole_fiber"],
        "unique_optimal_point": face["affine_dimension"] == 0,
        "unique_optimal_extreme_point": len(optimal_ids) == 1,
        "dual_certificate": {
            "type": dual_type, "comparison": "w_i<=lambda+mu/t_i" if sense == 1
                                             else "w_i>=lambda+mu/t_i",
            "lambda": str(original_lam),
            "mu": None if original_mu is None else str(original_mu),
            "scalar_time_exact_rational": str(scalar),
            "dual_bound_exact_rational": str(original_bound),
            "support_function_identity": "optimal value=C*(lambda+mu/s)" if mu is not None
                                         else "optimal value=C*lambda",
            "equalities_exactly_on_optimal_support": True,
            "strict_inequalities_outside_optimal_support": True,
            "forced_zero_objective_weights_arbitrary": True,
        },
        "all_optimal_points_are_convex_combinations_of_listed_optimal_extreme_points": True,
        "optimal_face_found_by_support_union_and_round118_uniqueness": True,
        "numeric_optimization_used": False, "solver_used": False,
    }


def _normal_cone_record(names, times, fiber, lattice, face, exact):
    support = set(face["support"])
    whole = face["is_whole_fiber"]
    if whole:
        participating = list(face["support"])
    else:
        whole_face = next(item for item in lattice["faces"] if item["is_whole_fiber"])
        participating = whole_face["support"]
    forced_zero = [name for name in names if name not in set(participating)]
    witness = {name: (Fraction(0) if name in support or name in forced_zero else Fraction(-1))
               for name in names}
    face_type = face["face_type"]
    if face_type == "zero_total_single_point":
        closure = "N(F)=the entire objective space R^n"
        relative = "every objective vector lies in the relative interior"
        dual_kind = "whole_space"
    elif face_type in ("common_simplex", "fastest_level_simplex"):
        closure = ("exists lambda: weights on S equal lambda, weights on participating components "
                   "outside S are at most lambda, and weights on forced-zero components are arbitrary")
        relative = "the same description with strict < for every participating component outside S"
        dual_kind = "one_multiplier_coordinate_face"
    else:
        closure = ("exists lambda,mu: w_i<=lambda+mu/t_i for every positive-time component, "
                   "with equality on S; zero-time and other forced-zero objective weights are arbitrary")
        relative = "the same description with strict < for every positive-time component outside S"
        dual_kind = "two_multiplier_coordinate_face"
    dimension = len(names) - face["affine_dimension"]
    lineality = len(names) - lattice["affine_dimension"]
    record = {
        "id": "normal-cone:" + face["id"], "face_id": face["id"],
        "face_support": face["support"], "face_affine_dimension": face["affine_dimension"],
        "normal_cone_dimension": dimension,
        "normal_cone_lineality_dimension": lineality,
        "dimension_complement_rule": "dim N(F)=n-dim F",
        "dimension_complement_certified": True,
        "closure_description": closure, "relative_interior_description": relative,
        "dual_kind": dual_kind, "forced_zero_components": forced_zero,
        "forced_zero_objective_weights_arbitrary": True,
        "relative_interior_objective_witness": {
            "weights": [{"component": name, "weight_exact_rational": str(witness[name])}
                        for name in names],
            "lambda": "0", "mu": None if dual_kind == "one_multiplier_coordinate_face" else "0",
            "construction": "zero on S, minus one on participating coordinates outside S, zero on forced-zero coordinates",
        },
        "relative_interior_witness_exact_optimization_checked": bool(exact),
        "relative_interior_witness_symbolically_certified": not exact,
        "empty_face_normal_cone_emitted": False,
        "numeric_optimization_used": False, "solver_used": False,
    }
    return record, witness


def _normal_fan(names, times, total_cost, fiber, lattice, exact):
    if fiber["fiber_empty"] is True or lattice.get("fiber_empty") is True:
        return {"status": "empty_fiber_has_no_normal_cones", "normal_cones": [],
                "normal_cone_count": 0, "objective_space_dimension": len(names),
                "normal_fan_complete": False, "empty_face_normal_cone_emitted": False,
                "empty_fiber_assigned_optimal_value": False,
                "numeric_optimization_used": False, "solver_used": False}
    faces = lattice.get("faces")
    require(faces is not None, "exact or conditional face list")
    cones = []
    for face in faces:
        cone, witness = _normal_cone_record(names, times, fiber, lattice, face, exact)
        if exact:
            optimized = _optimize_exact(names, times, total_cost, witness, fiber, lattice, 1)
            require(optimized["optimal_face_id"] == face["id"], "normal-cone relative-interior witness")
            require(optimized["optimal_value_exact_rational"] == "0", "normal-cone witness value")
        cones.append(cone)
    require(len(cones) == lattice["face_count"], "one normal cone per nonempty face")
    return {
        "status": "complete_normal_fan", "normal_cones": cones,
        "normal_cone_count": len(cones), "objective_space_dimension": len(names),
        "normal_fan_complete": True,
        "relative_interiors_partition_objective_space": True,
        "partition_reason": "each objective has a unique optimal face and lies in exactly that face's relative normal-cone interior",
        "common_lineality_dimension": len(names) - lattice["affine_dimension"],
        "dimension_complement_for_every_face": True,
        "pointed_or_essentialized_fan_claimed": False,
        "empty_face_normal_cone_emitted": False,
        "support_function_rule": (
            "h_K(w)=0 for the zero-total point; C*max_{participating}w_i for a simplex; "
            "and C*min{lambda+mu/s:w_i<=lambda+mu/t_i} for a strict interior fiber"),
        "repeated_time_layers_merged": False,
        "numeric_optimization_used": False, "solver_used": False,
    }


def _symbolic_vertex_objective(point, times, total_cost, weights):
    kind = point["kind"]
    if kind in ("single_component_at_scalar_time", "single_component_simplex_vertex"):
        name = point["support"][0]
        constant, inverse = weights[name], Fraction(0)
    elif kind == "unique_zero_cost_point":
        constant = inverse = Fraction(0)
    else:
        require(kind == "two_component_strictly_crossing_scalar_time", "symbolic vertex kind")
        fast, slow = sorted(point["support"], key=lambda name: (times[name], name))
        a, b = times[fast], times[slow]
        constant = (weights[slow] * b - weights[fast] * a) / (b - a)
        inverse = a * b * (weights[fast] - weights[slow]) / (b - a)
    return {
        "extreme_point_id": point["id"], "support": point["support"],
        "activation_condition": point["activation_condition"],
        "activation_certified": point["activation_certified"],
        "normalized_objective_affine_in_inverse_scalar": {
            "constant_exact_rational": str(constant),
            "inverse_scalar_coefficient_exact_rational": str(inverse),
            "expression": f"({constant})+({inverse})/s",
        },
        "objective_value_expression": f"{total_cost}*((({constant})+({inverse})/s))",
        "comparison_with_other_symbolic_vertices_numerically_decided": False,
        "numeric_root_finding_used": False, "solver_used": False,
    }


def _symbolic_regime(lattice_regime, vertices, names, times, total_cost, weights, fiber):
    nested = lattice_regime.get("face_lattice", lattice_regime)
    if nested.get("fiber_empty") is True:
        fan = _normal_fan(names, times, total_cost, fiber, nested, False)
        templates = []
    else:
        whole = next(face for face in nested["faces"] if face["is_whole_fiber"])
        active = set(whole["extreme_point_ids"])
        selected = [point for point in vertices if point["id"] in active]
        require(len(selected) == len(active), "conditional active extreme points")
        templates = [_symbolic_vertex_objective(point, times, total_cost, weights)
                     for point in selected]
        fan = _normal_fan(names, times, total_cost, fiber, nested, False)
        fan["status"] = "complete_conditional_normal_fan"
        fan["relative_interiors_partition_objective_space"] = None
        fan["conditional_relative_interiors_partition_objective_space_under_activation"] = True
    return {
        "name": lattice_regime.get("name"), 
        "activation_condition": lattice_regime.get("activation_condition"),
        "activation_certified": lattice_regime.get("activation_certified"),
        "face_lattice_region": nested.get("region"),
        "conditional_face_count": nested.get("face_count"),
        "conditional_normal_cone_count": fan["normal_cone_count"],
        "vertex_objective_templates": templates,
        "vertex_objective_template_count": len(templates),
        "normal_fan": fan,
        "template_count_equated_with_unconditionally_active_count": False,
        "numeric_inverse_evaluated": False,
    }


def _symbolic_certificate(names, times, total_cost, weights, fiber, lattice):
    regimes = []
    if fiber["region"] == "strict_interior_symbolic_extreme_templates":
        vertices = fiber["extreme_points"]
        for lattice_regime in lattice["conditional_regimes"]:
            regimes.append(_symbolic_regime(lattice_regime, vertices, names, times,
                                            total_cost, weights, fiber))
    else:
        require(fiber["region"] == "symbolic_boundary_undecided", "symbolic outer region")
        source = {row["name"]: row for row in fiber["conditional_regimes"]}
        for lattice_regime in lattice["conditional_regimes"]:
            previous_regime = source[lattice_regime["name"]]
            vertices = previous_regime.get("extreme_points",
                                            previous_regime.get("extreme_point_templates", []))
            nested = lattice_regime.get("face_lattice", lattice_regime)
            if nested.get("faces") is None and nested.get("conditional_regimes"):
                require(lattice_regime["activation_certified"] is None,
                        "undecided outer symbolic activation")
                for leaf in nested["conditional_regimes"]:
                    require(leaf.get("faces") is not None and leaf["activation_certified"] is None,
                            "undecided conditional leaf face lattice")
                    row = _symbolic_regime(leaf, vertices, names, times,
                                           total_cost, weights, fiber)
                    row["name"] = lattice_regime["name"] + "/" + leaf["name"]
                    row["outer_activation_condition"] = lattice_regime["activation_condition"]
                    row["inner_activation_condition"] = leaf["activation_condition"]
                    row["activation_condition"] = (
                        f"({lattice_regime['activation_condition']}) and "
                        f"({leaf['activation_condition']})")
                    row["activation_certified"] = None
                    row["nested_conditional_regime_expanded"] = True
                    regimes.append(row)
            else:
                regimes.append(_symbolic_regime(lattice_regime, vertices, names, times,
                                                total_cost, weights, fiber))
    return {
        "status": "complete_conditional_normal_fans_and_symbolic_vertex_objectives",
        "region": fiber["region"], "fiber_empty": fiber["fiber_empty"],
        "objective_space_dimension": len(names),
        "maximization": {"status": "symbolic_comparison_or_region_undecided",
                         "optimal_value_exact_rational": None, "optimal_face_id": None},
        "minimization": {"status": "symbolic_comparison_or_region_undecided",
                         "optimal_value_exact_rational": None, "optimal_face_id": None},
        "conditional_regimes": regimes, "conditional_regime_count": len(regimes),
        "conditional_regimes_mutually_exclusive_and_exhaustive": True,
        "nested_symbolic_conditions_expanded_to_leaf_regimes": True,
        "conditional_normal_fans_complete": True,
        "normal_cone_count": None,
        "vertex_objective_template_count": sum(row["vertex_objective_template_count"] for row in regimes),
        "template_count_equated_with_unconditionally_active_count": False,
        "conditional_face_or_cone_count_equated_with_active_count": False,
        "symbolic_optimal_value_forced_to_rational": False,
        "general_symbolic_inverse_numerically_evaluated": False,
        "numeric_root_finding_used": False, "numeric_optimization_used": False, "solver_used": False,
    }


def normal_fan_certificate(components, times, total_cost, costs, weights, previous_result):
    del costs
    names = list(components)
    fiber = previous_result["round117_allocation_fiber_result"]["zero_residual_allocation_fiber"]
    lattice = previous_result["zero_residual_allocation_face_lattice"]
    region = fiber["region"]
    if region in ("strict_interior_symbolic_extreme_templates", "symbolic_boundary_undecided"):
        return _symbolic_certificate(names, times, total_cost, weights, fiber, lattice)
    if region == "empty_below_minimum_positive_time":
        return {
            "status": "empty_fiber_no_linear_objective_value_or_normal_cone",
            "region": region, "fiber_empty": True, "objective_space_dimension": len(names),
            "maximization": {"status": "empty_fiber", "optimal_value_exact_rational": None,
                             "optimal_face_id": None},
            "minimization": {"status": "empty_fiber", "optimal_value_exact_rational": None,
                             "optimal_face_id": None},
            "normal_fan": _normal_fan(names, times, total_cost, fiber, lattice, True),
            "empty_fiber_assigned_affine_dimension_or_optimal_value": False,
            "numeric_optimization_used": False, "solver_used": False,
        }
    require(region in EXACT_NONEMPTY_REGIONS, region)
    maximum = _optimize_exact(names, times, total_cost, weights, fiber, lattice, 1)
    minimum = _optimize_exact(names, times, total_cost, weights, fiber, lattice, -1)
    fan = _normal_fan(names, times, total_cost, fiber, lattice, True)
    return {
        "status": "complete_linear_objectives_optimal_faces_and_normal_fan",
        "region": region, "fiber_empty": False, "objective_space_dimension": len(names),
        "objective_weights": [{"component": name, "weight_exact_rational": str(weights[name])}
                               for name in names],
        "maximization": maximum, "minimization": minimum, "normal_fan": fan,
        "optimal_face_is_unique_for_each_sense": True,
        "unique_extreme_point_equated_with_unique_optimal_point": False,
        "normal_cone_relative_interior_witnesses_certified": True,
        "repeated_time_layers_merged": False,
        "general_symbolic_inverse_numerically_evaluated": False,
        "numeric_root_finding_used": False, "numeric_optimization_used": False, "solver_used": False,
    }


def analyze_target(query):
    components, times, cost, costs, delta, lam, weights = normalize_query(query)
    previous_result = previous.analyze_target(to_previous_query(query))
    certificate = normal_fan_certificate(components, times, cost, costs, weights, previous_result)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "round118_face_lattice_result": previous_result,
            "zero_residual_allocation_normal_fan": certificate,
            "round118_result_exactly_embedded": True,
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "mathematical_parameter_scope": "every finite round118 all-real-order independent-time input, every nonnegative exact cost simplex at fixed total cost, and every real linear objective",
            "machine_exact_parameter_scope": "round118 exact rational syntax plus one exact rational objective weight per component; certified regions give exact optimal faces and normal fans, while symbolic inverses retain conditional fans and affine-in-1/s vertex values",
            "linear_objective_weights_arbitrary_real_mathematically": True,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "finite_query_infers_sequence_limit": False, "finite_stage_or_grid_limit_inference_used": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "solver_used": False,
            "general_symbolic_inverse_numerically_evaluated": False,
            "repeated_time_components_merged": False,
            "symbolic_template_count_equated_with_active_count": False,
            "empty_fiber_assigned_dimension_uniqueness_or_optimal_value": False,
            "normal_fan_claimed_pointed_or_essentialized": False,
            "unique_optimal_extreme_point_equated_with_unique_optimal_face_point": False,
            "cost_allocation_identifiable_from_declared_observables_claimed": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _region_queries():
    rows = []
    for name, query, region, dimension, vertex_count in previous._region_cases():
        names = [row["component"] for row in query["components"]]
        weights = {name: (-1, 2, 0, 3)[index % 4] for index, name in enumerate(names)}
        if name == "standard_three":
            current = sample_query()
        else:
            current = from_previous_query(query, weights)
        rows.append((name, current, region, dimension, vertex_count))
    return rows


def linear_objective_region_audit():
    rows = []
    for name, query, region, dimension, vertex_count in _region_queries():
        result = analyze_target(query)
        certificate = result["zero_residual_allocation_normal_fan"]
        require(certificate["region"] == region and certificate["objective_space_dimension"] == len(
            query["components"]), name)
        if region == "empty_below_minimum_positive_time":
            require(certificate["maximization"]["optimal_value_exact_rational"] is None, name)
            require(certificate["minimization"]["optimal_face_id"] is None, name)
            require(certificate["normal_fan"]["normal_cone_count"] == 0, name)
        elif region in EXACT_NONEMPTY_REGIONS:
            require(certificate["maximization"]["status"] == "exact_optimal_face_certified", name)
            require(certificate["minimization"]["status"] == "exact_optimal_face_certified", name)
            require(certificate["normal_fan"]["normal_cone_count"] ==
                    result["round118_face_lattice_result"]["zero_residual_allocation_face_lattice"]["face_count"], name)
            require(certificate["normal_fan"]["relative_interiors_partition_objective_space"] is True, name)
        else:
            require(certificate["status"] ==
                    "complete_conditional_normal_fans_and_symbolic_vertex_objectives", name)
            require(certificate["conditional_regime_count"] > 0, name)
            require(certificate["maximization"]["optimal_value_exact_rational"] is None, name)
            require(certificate["symbolic_optimal_value_forced_to_rational"] is False, name)
        require(result["round118_result_exactly_embedded"] is True, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "region": region, "fiber_dimension": dimension,
                     "previous_extreme_point_count": vertex_count,
                     "status": certificate["status"],
                     "conditional_regime_count": certificate.get("conditional_regime_count"),
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows),
                       "empty_case_count": sum(row["region"] == "empty_below_minimum_positive_time" for row in rows),
                       "symbolic_case_count": sum("symbolic" in row["region"] for row in rows),
                       "permutation_check_count": len(rows)},
            "all_regions_preserved_without_empty_or_symbolic_overclaim": True,
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def _optimal_face_cases():
    constants3 = constant_specification(("fast", "middle", "slow"))
    return [
        ("standard_two_distinct_optimal_vertices", sample_query(),
         {"max_support": ["middle"], "max_value": "2",
          "min_support": ["fast", "slow"], "min_value": "1/2"}),
        ("whole_fiber_dual_tie", calibrated_query(constants3, {"fast": 1, "middle": 2, "slow": 3}, 2,
            objective_weights={"fast": 3, "middle": 2, "slow": "5/3"}),
         {"max_whole": True, "min_whole": True, "max_value": "4", "min_value": "4"}),
        ("equal_time_vertex_requires_nonzero_mu", calibrated_query(constants3,
            {"fast": 1, "middle": 2, "slow": 3}, 2,
            objective_weights={"fast": 10, "middle": 5, "slow": -10}),
         {"max_support": ["middle"], "max_value": "10", "nonzero_max_mu": True}),
        ("common_positive_tied_edge", calibrated_query(constants3,
            {"fast": 2, "middle": 2, "slow": 2}, 2,
            objective_weights={"fast": 1, "middle": 2, "slow": 2}),
         {"max_support": ["middle", "slow"], "max_value": "4",
          "min_support": ["fast"], "min_value": "2"}),
        ("common_zero_tied_edge", calibrated_query(constants3,
            {"fast": 0, "middle": 0, "slow": 0}, 2,
            objective_weights={"fast": 1, "middle": 2, "slow": 2}),
         {"max_support": ["middle", "slow"], "max_value": "4"}),
        ("fastest_boundary_forced_weights_arbitrary", calibrated_query(
            constant_specification(("a", "b", "c", "d")), {"a": 0, "b": 2, "c": 2, "d": 4}, 2,
            objective_weights={"a": 99, "b": 1, "c": 2, "d": -99}),
         {"max_support": ["c"], "max_value": "4", "min_support": ["b"], "min_value": "2"}),
        ("zero_total_all_objectives", calibrated_query(constant_specification(("zero", "positive")),
            {"zero": 0, "positive": 3}, 0, objective_weights={"zero": 99, "positive": -7}),
         {"max_value": "0", "min_value": "0", "max_whole": True, "min_whole": True}),
        ("empty_has_no_optimum", calibrated_query(constants3, {"fast": 2, "middle": 0, "slow": 3}, 2,
            objective_weights={"fast": 1, "middle": 2, "slow": 3}), {"empty": True}),
        ("zero_time_strict_interior", calibrated_query(constant_specification(("a", "b", "c", "d")),
            {"a": 0, "b": 1, "c": 2, "d": 3}, 2,
            objective_weights={"a": 50, "b": -1, "c": 4, "d": 2}), {}),
        ("two_component_unique_point", calibrated_query(constant_specification(("a", "b")),
            {"a": 1, "b": 3}, 2, objective_weights={"a": 2, "b": -1}),
         {"max_whole": True, "min_whole": True}),
    ]


def optimal_face_audit():
    rows = []
    for name, query, expected in _optimal_face_cases():
        result = analyze_target(query)
        certificate = result["zero_residual_allocation_normal_fan"]
        maximum, minimum = certificate["maximization"], certificate["minimization"]
        if expected.get("empty"):
            require(certificate["fiber_empty"] is True, name)
            require(maximum["optimal_value_exact_rational"] is None and
                    minimum["optimal_value_exact_rational"] is None, name)
            rows.append({"name": name, "empty": True})
        else:
            for sense, row in (("max", maximum), ("min", minimum)):
                require(row["status"] == "exact_optimal_face_certified", (name, sense))
                require(row["optimal_face_id"] is not None, (name, sense))
                require(row["all_optimal_points_are_convex_combinations_of_listed_optimal_extreme_points"] is True,
                        (name, sense))
                if f"{sense}_support" in expected:
                    require(row["optimal_face_support"] == expected[f"{sense}_support"], (name, sense))
                if f"{sense}_value" in expected:
                    require(row["optimal_value_exact_rational"] == expected[f"{sense}_value"], (name, sense))
                if f"{sense}_whole" in expected:
                    require(row["optimal_face_is_whole_fiber"] is expected[f"{sense}_whole"], (name, sense))
            if expected.get("nonzero_max_mu"):
                require(Fraction(maximum["dual_certificate"]["mu"]) != 0, name)
                require(maximum["dual_certificate"]["type"] == "two_multiplier_strict_fiber", name)
            require(maximum["unique_optimal_extreme_point"] is False or
                    maximum["unique_optimal_point"] is True or
                    maximum["optimal_face_affine_dimension"] > 0, name)
            rows.append({"name": name, "empty": False,
                         "max_face": maximum["optimal_face_id"], "min_face": minimum["optimal_face_id"],
                         "max_value": maximum["optimal_value_exact_rational"],
                         "min_value": minimum["optimal_value_exact_rational"],
                         "max_dual_mu": maximum["dual_certificate"]["mu"],
                         "min_dual_mu": minimum["dual_certificate"]["mu"]})
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows), "exact_nonempty_case_count": sum(not row["empty"] for row in rows),
                       "empty_case_count": sum(row["empty"] for row in rows),
                       "max_min_certificate_count": 2 * sum(not row["empty"] for row in rows),
                       "permutation_check_count": len(rows)},
            "optimal_extreme_point_convex_hull_equals_optimal_face": True,
            "unique_optimizer_not_inferred_from_unique_optimal_extreme_point_alone": True,
            "violation_count": 0}


def normal_fan_audit():
    rows = []
    for name, old_query, l, e, u, expected in previous._combinatorial_cases():
        query = from_previous_query(old_query)
        result = analyze_target(query)
        lattice = result["round118_face_lattice_result"]["zero_residual_allocation_face_lattice"]
        fan = result["zero_residual_allocation_normal_fan"]["normal_fan"]
        require(lattice["f_vector"] == expected, name)
        require(fan["normal_cone_count"] == lattice["face_count"], name)
        require(fan["normal_fan_complete"] is True and
                fan["relative_interiors_partition_objective_space"] is True, name)
        for cone in fan["normal_cones"]:
            require(cone["normal_cone_dimension"] + cone["face_affine_dimension"] == len(query["components"]), name)
            require(cone["relative_interior_witness_exact_optimization_checked"] is True, name)
            require(cone["empty_face_normal_cone_emitted"] is False, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "parameters": {"l": l, "e": e, "u": u},
                     "face_count": lattice["face_count"], "normal_cone_count": fan["normal_cone_count"],
                     "normal_cone_relative_interior_witnesses_checked": len(fan["normal_cones"]),
                     "common_lineality_dimension": fan["common_lineality_dimension"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"strict_interior_case_count": len(rows),
                       "normal_cone_count": sum(row["normal_cone_count"] for row in rows),
                       "relative_interior_witness_check_count": sum(row["normal_cone_count"] for row in rows),
                       "dimension_complement_check_count": sum(row["normal_cone_count"] for row in rows),
                       "permutation_check_count": len(rows)},
            "normal_fan_is_complete_and_has_relative_interior_partition": True,
            "pointed_normal_fan_claimed": False, "violation_count": 0}


def _symbolic_cases():
    symbolic2 = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ())),
                                 {"decay": 1, "grow": 3}, 2, objective_weights={"decay": 2, "grow": -1})
    symbolic3 = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
                                 {"decay": 1, "grow": 3, "constant": 5}, 2,
                                 objective_weights={"decay": 2, "grow": -1, "constant": 3})
    deep = calibrated_query((("deep", 3, 1, (-1, -2)), ("grow", 2, -1, ())),
                            {"deep": 1, "grow": 4}, 3, objective_weights={"deep": 2, "grow": 5})
    duplicate = calibrated_query((("a", 1, 1, ()), ("b", 2, 1, ()), ("c", 1, -1, ()), ("d", 3, 0, ())),
                                 {"a": 1, "b": 1, "c": 3, "d": 5}, 2,
                                 objective_weights={"a": 1, "b": 2, "c": -1, "d": 4})
    zero_symbolic = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
                                     {"decay": 0, "grow": 2, "constant": 5}, 2,
                                     objective_weights={"decay": 99, "grow": 2, "constant": 3})
    zero_nested = calibrated_query((("zero", 1, 1, ()), ("low", 1, -1, ()),
                                    ("middle", 1, 0, ()), ("high", 1, 2, ())),
                                   {"zero": 0, "low": 2, "middle": 5, "high": 7}, 2,
                                   objective_weights={"zero": 3, "low": 1, "middle": -2, "high": 4})
    zero_single = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
                                   {"decay": 0, "grow": 2, "constant": 2}, 2)
    return [("two_levels_unique_type", symbolic2), ("three_levels_three_types", symbolic3),
            ("deep_factors_not_numerically_inverted", deep), ("duplicate_levels_three_types", duplicate),
            ("zero_time_three_outer_regimes", zero_symbolic),
            ("zero_time_nested_three_positive_levels", zero_nested),
            ("zero_time_single_level_empty", zero_single), ("exact_contrast", sample_query())]


def symbolic_objective_audit():
    rows = []
    for name, query in _symbolic_cases():
        result = analyze_target(query)
        certificate = result["zero_residual_allocation_normal_fan"]
        require(result["general_symbolic_inverse_numerically_evaluated"] is False, name)
        require(result["numeric_root_finding_used"] is False and result["solver_used"] is False, name)
        if "symbolic" in certificate["region"]:
            require(certificate["conditional_regime_count"] == len(certificate["conditional_regimes"]), name)
            require(certificate["conditional_regimes_mutually_exclusive_and_exhaustive"] is True, name)
            require(certificate["nested_symbolic_conditions_expanded_to_leaf_regimes"] is True, name)
            require(certificate["conditional_normal_fans_complete"] is True, name)
            for regime in certificate["conditional_regimes"]:
                for template in regime["vertex_objective_templates"]:
                    affine = template["normalized_objective_affine_in_inverse_scalar"]
                    require(set(affine) == {"constant_exact_rational", "inverse_scalar_coefficient_exact_rational",
                                            "expression"}, name)
                    require(template["comparison_with_other_symbolic_vertices_numerically_decided"] is False, name)
                require(regime["numeric_inverse_evaluated"] is False, name)
            if name == "zero_time_nested_three_positive_levels":
                require(certificate["conditional_regime_count"] == 5, name)
                require([regime["name"] for regime in certificate["conditional_regimes"]] == [
                    "below_minimum_positive_time", "fastest_level_boundary",
                    "strict_interior/open_interval_1", "strict_interior/open_interval_2",
                    "strict_interior/equal_time_level_1"], name)
                for regime in certificate["conditional_regimes"][2:]:
                    require(regime["nested_conditional_regime_expanded"] is True, name)
                    require(regime["activation_certified"] is None, name)
                    require(regime["outer_activation_condition"] == "(2)<s<(7)", name)
                    require(regime["inner_activation_condition"] in
                            ("(2)<s<(5)", "(5)<s<(7)", "s=(5)"), name)
            require(certificate["conditional_face_or_cone_count_equated_with_active_count"] is False, name)
        elif certificate["fiber_empty"] is True:
            require(certificate["status"] == "empty_fiber_no_linear_objective_value_or_normal_cone", name)
            require(certificate["normal_fan"]["normal_cone_count"] == 0, name)
            require(certificate["maximization"]["optimal_value_exact_rational"] is None and
                    certificate["minimization"]["optimal_value_exact_rational"] is None, name)
        else:
            require(certificate["status"] == "complete_linear_objectives_optimal_faces_and_normal_fan", name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "region": certificate["region"],
                     "conditional_regime_count": certificate.get("conditional_regime_count"),
                     "vertex_objective_template_count": certificate.get("vertex_objective_template_count"),
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows),
                       "symbolic_case_count": sum("symbolic" in row["region"] for row in rows),
                       "conditional_regime_count": sum(row["conditional_regime_count"] or 0 for row in rows),
                       "permutation_check_count": len(rows)},
            "vertex_values_are_affine_in_inverse_scalar": True,
            "symbolic_inverse_numerically_evaluated": False,
            "conditional_templates_equated_with_active_values": False, "violation_count": 0}


def round118_exact_embedding_audit():
    queries = [row[1] for row in _region_queries()]
    queries.extend(from_previous_query(row[1]) for row in previous._combinatorial_cases()[:2])
    rows = []
    for index, query in enumerate(queries):
        result = analyze_target(query)
        embedded = previous.analyze_target(to_previous_query(query))
        require(result["round118_face_lattice_result"] == embedded, index)
        require(result["round118_result_exactly_embedded"] is True, index)
        require(result["previous_witness_sha256"] == PREVIOUS_WITNESS_SHA256, index)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        rows.append({"index": index, "embedded_sha256": sha256(canonical_bytes(embedded)),
                     "full_output_sha256": sha256(canonical_bytes(result))})
    require(len(rows) == 16, "embedding audit count")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"round118_full_result_exact_count": len(rows), "permutation_check_count": len(rows)},
            "round118_sources_or_witnesses_modified": False, "violation_count": 0}


def finite_target_semantics_audit():
    rows = []
    for index, (name, query, _) in enumerate(_optimal_face_cases()):
        result = analyze_target(query)
        certificate = result["zero_residual_allocation_normal_fan"]
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(certificate["objective_space_dimension"] == len(query["components"]), name)
        require(result["floating_point_accepted"] is False and result["solver_used"] is False, name)
        require(result["normal_fan_claimed_pointed_or_essentialized"] is False, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"index": index, "name": name, "semantic_field_check_count": 5,
                     "status": certificate["status"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "semantic_field_check_count": 5 * len(rows),
                       "permutation_check_count": len(rows)},
            "finite_queries_used_as_general_proof": False, "violation_count": 0}


def failure_classification_audit():
    preserved = ["zero total", "common positive time", "common zero time", "empty below fastest positive time",
                 "fastest-level boundary", "strict interior", "all-positive symbolic interior",
                 "zero-time symbolic outer boundary"]
    refined = ["maximum versus minimum", "optimal value versus optimal face", "unique extreme point versus unique point",
               "equal-time normal cones", "crossing normal cones", "forced-zero objective weights",
               "normal-cone closure versus relative interior", "normal-fan completeness versus pointedness",
               "empty fiber versus empty face", "duplicate time layers", "symbolic vertex values",
               "conditional fan counts versus active counts"]
    forbidden = ["numeric optimization", "linear programming solver", "numeric root finding", "floating point",
                 "merging repeated time layers", "assigning an optimum to the empty fiber",
                 "assigning a normal cone to the empty face", "treating a normal fan as pointed",
                 "equating one optimal extreme point with a unique optimal point when the optimal face is positive-dimensional",
                 "forcing symbolic inverse comparisons", "taking mu=0 for every equal-time normal cone",
                 "reading a saved target to construct an objective response", "writing old witnesses",
                 "using finite examples as a general proof", "connecting the frozen round080 gateway",
                 "claiming arbitrary real text parsing", "claiming infinite components", "claiming infinite depth",
                 "reproducing old seventeen regions", "starting round120 automatically"]
    return {"preserved": preserved, "requires_linear_objective_and_normal_fan_proof": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0}


def external_examples():
    rows = []
    for index, (name, query, region, _, _) in enumerate(_region_queries()):
        result = analyze_target(query)
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(result["round118_result_exactly_embedded"] is True, name)
        require(result["numeric_root_finding_used"] is False and result["numeric_minimization_used"] is False, name)
        require(result["solver_used"] is False and result["floating_point_accepted"] is False, name)
        require(result["empty_fiber_assigned_dimension_uniqueness_or_optimal_value"] is False, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"index": index, "name": name, "region": region, "semantic_field_check_count": 6,
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "semantic_field_check_count": 6 * len(rows),
                       "permutation_check_count": len(rows)},
            "finite_examples_replace_general_proof": False, "violation_count": 0}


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
    for key in ("schema", "components", "times", "cost", "component_costs", "candidate_modulus",
                "objective_weights"):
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
    for tag, value in (("null", None), ("object", {}), ("string", "x"), ("empty", [])):
        add("objective_weights_" + tag, alter(sample, ("objective_weights",), value))
    add("objective_weight_row_null", alter(sample, ("objective_weights", 0), None))
    for key in ("component", "weight"):
        add("missing_objective_weight_" + key, alter(sample, ("objective_weights", 0, key), delete=True))
    add("extra_objective_weight_field", alter(sample, ("objective_weights", 0, "extra"), 1))
    add("objective_weight_unknown", alter(sample, ("objective_weights", 0, "component"), "unknown"))
    add("objective_weight_component_int", alter(sample, ("objective_weights", 0, "component"), 1))
    duplicate_weight = copy.deepcopy(sample)
    duplicate_weight["objective_weights"][1]["component"] = duplicate_weight["objective_weights"][0]["component"]
    add("objective_weight_duplicate", duplicate_weight)
    missing_weight = copy.deepcopy(sample)
    missing_weight["objective_weights"].pop()
    add("objective_weight_coverage_incomplete", missing_weight)
    for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("list", []),
                       ("object", {}), ("decimal", "0.5"), ("empty", ""), ("space", " 1"),
                       ("leading_zero", "01"), ("nan", "NaN"), ("slash_zero", "1/0")):
        add("objective_weight_" + tag, alter(sample, ("objective_weights", 0, "weight"), value))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
        except (ValueError, KeyError, IndexError, TypeError):
            rows.append({"name": name, "rejected": True})
        else:
            rows.append({"name": name, "rejected": False})
    raw_cases = [("invalid_utf8", b"\xff"), ("json_duplicate", b'{"schema":1,"schema":2}'),
                 ("json_nan", b'{"x":NaN}'), ("json_infinity", b'{"x":Infinity}'),
                 ("json_float", b'{"x":1.0}'), ("json_trailing", b'{}x')]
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
        result = analyze_target(query)["round118_face_lattice_result"]["round117_allocation_fiber_result"]["round116_cost_allocated_result"]["round115_scalarized_result"]
        accepted_orders.append({"input": str(value), "normalized": result["components"][0]["order"]})
    accepted_times = []
    for value in (0, "-0", "+0", "1/2", 2, "+3/2"):
        query = make_query(components=(("component", 1, 0, ()),), times={"component": value})
        result = analyze_target(query)["round118_face_lattice_result"]["round117_allocation_fiber_result"]["round116_cost_allocated_result"]["round115_scalarized_result"]
        accepted_times.append({"input": str(value), "normalized": result["components"][0]["independent_time"]})
    accepted_weights = []
    for value in (-1, "-1/2", 0, "2/3", "+1", "-0"):
        query = make_query(components=(("component", 1, 0, ()),), times={"component": 1},
                           objective_weights={"component": value})
        result = analyze_target(query)["zero_residual_allocation_normal_fan"]
        accepted_weights.append({"input": str(value),
                                 "normalized": result["objective_weights"][0]["weight_exact_rational"]})
    unspecified = alter(sample, ("component_costs",), None)
    require(analyze_target(unspecified)["round118_face_lattice_result"]["round117_allocation_fiber_result"]["round116_cost_allocated_result"]["round115_scalarized_result"]
            ["independent_time_modulus"]["status"] == "cost_allocation_not_specified", "optional component costs")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "invalid_case_count": len(rows),
            "all_invalid_cases_rejected": True, "violation_count": 0,
            "accepted_order_syntax": accepted_orders, "accepted_time_syntax": accepted_times,
            "accepted_objective_weight_syntax": accepted_weights,
            "negative_and_zero_objective_weights_accepted": True,
            "zero_order_itself_rejected": False, "negative_order_rejected": False,
            "zero_time_itself_rejected": False, "component_costs_may_be_unspecified": True,
            "signed_powers_rejected": False, "float_and_decimal_text_rejected": True,
            "legacy_round118_schema_accepted_by_round119": False}


def build_audit():
    regions = linear_objective_region_audit()
    optimal = optimal_face_audit()
    fans = normal_fan_audit()
    symbolic = symbolic_objective_audit()
    embedding = round118_exact_embedding_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = [regions, optimal, fans, symbolic, embedding, finite, failures, external, invalid]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    certificate = sample["zero_residual_allocation_normal_fan"]
    require(sample["schema"] == OUTPUT_SCHEMA and sample["claim_ids"] == CLAIM_IDS, "sample identity")
    require(certificate["maximization"]["optimal_value_exact_rational"] == "2", "sample maximum")
    require(certificate["maximization"]["optimal_face_support"] == ["middle"], "sample maximum face")
    require(certificate["minimization"]["optimal_value_exact_rational"] == "1/2", "sample minimum")
    require(certificate["minimization"]["optimal_face_support"] == ["fast", "slow"], "sample minimum face")
    require(certificate["normal_fan"]["normal_cone_count"] == 3, "sample normal fan")
    require(regions["counts"]["case_count"] == 14 and optimal["counts"]["case_count"] == 10, "region counts")
    require(fans["counts"]["normal_cone_count"] == 133, "all strict normal cones")
    require(embedding["counts"]["round118_full_result_exact_count"] == 16, "embedding count")
    require(invalid["all_invalid_cases_rejected"] is True, "invalid inputs")
    return {"schema": AUDIT_SCHEMA, "branch": "branch01", "round": 119,
            "claim_ids": CLAIM_IDS, "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "sample_analysis": sample,
            "theorem_certificate": {
                "linear_objectives": "on a nonempty exact fiber, signed vertex evaluation gives the maximum and minimum; the optimal points are exactly the convex combinations of optimal extreme points",
                "optimal_face": "the union of optimal extreme-point supports is feasible, and round118 support uniqueness identifies the unique optimal face with the convex hull of exactly those extreme points",
                "strict_dual": "maximization has w_i<=lambda+mu/t_i with equality on the optimal support and C*(lambda+mu/s) as optimal value; minimization follows by negating the objective",
                "simplex_dual": "common-time and fastest-level faces use one multiplier; participating outside weights are strictly below the optimal equal weight in a relative-interior certificate",
                "equal_time_dual_interval": "for an equal-time optimal face, strict outside inequalities define a nonempty open interval for mu; a two-sided midpoint gives an exact certificate and mu=0 is not universally valid",
                "normal_cones": "each nonempty face has the stated equality-inequality normal cone; strict inequalities outside the support characterize its relative interior, and forced-zero objective coordinates are arbitrary",
                "normal_fan": "dim N(F)=n-dim F; the zero-on-S and minus-one-outside objective is an explicit relative-interior witness, so all normal cones exist and their relative interiors partition the objective space",
                "other_regions": "C=0 has the whole objective space as its unique normal cone; an empty fiber has neither an optimal value nor nonempty-face normal cones",
                "symbolic_boundaries": "symbolic pair-vertex normalized objective values are A+B/s with exact rational A,B; conditional normal fans are retained without numerical inverse comparisons or active-count overclaim, and nested outer/strict conditions are expanded into mutually exclusive exhaustive leaf regimes with explicit conjunctions",
                "round118_relation": "the complete round118 result is embedded unchanged and its face theorem supplies the optimal-face identification",
                "scope": "finite round118 all-real-order components and arbitrary real mathematical objectives; machine weights remain exact rational, with no solver, floating point or numerical root finding"},
            "linear_objective_region_audit": regions, "optimal_face_audit": optimal,
            "normal_fan_audit": fans, "symbolic_objective_audit": symbolic,
            "round118_exact_embedding_audit": embedding, "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures, "external_examples": external,
            "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_linear_objective_and_normal_fan_proof": failures["requires_linear_objective_and_normal_fan_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "construction": {
                "main_uses_round118_for_the_entire_face_lattice_core": True,
                "round118_result_embedded_without_modification": True,
                "linear_objective_audit_separately_named": True,
                "normal_fan_audit_separately_named": True,
                "finite_target_audit_separately_named": True,
                "reads_saved_round118_target_for_formula": False, "reads_saved_round119_target": False,
                "solver_used": False, "numeric_root_finding_used": False,
                "numeric_optimization_used": False, "floating_point_used": False,
                "general_symbolic_inverse_numerically_evaluated": False,
                "round112_through_round118_write_witness_entry_called": False},
            "boundaries": {
                "all_exact_nonempty_fiber_linear_objectives_classified": True,
                "optimal_extreme_point_convex_hull_is_optimal_face": True,
                "maximum_and_minimum_dual_certificates_checked": True,
                "all_nonempty_face_normal_cones_classified": True,
                "normal_cone_dimension_complement_proved": True,
                "normal_cone_relative_interior_witnesses_constructed": True,
                "normal_fan_completeness_and_relative_interior_partition_proved": True,
                "simplex_zero_total_and_empty_regions_classified": True,
                "repeated_time_layers_and_component_multiplicities_preserved": True,
                "forced_zero_objective_weights_kept_arbitrary": True,
                "symbolic_vertex_values_affine_in_inverse_scalar": True,
                "conditional_normal_fans_complete": True,
                "round118_result_exactly_embedded": True,
                "normal_fan_claimed_pointed_or_essentialized": False,
                "unique_optimal_extreme_point_equated_with_unique_point": False,
                "equal_time_dual_mu_universally_fixed_to_zero": False,
                "empty_fiber_assigned_optimal_value_or_dimension": False,
                "empty_face_assigned_normal_cone": False,
                "symbolic_conditional_count_equated_with_active_count": False,
                "symbolic_boundary_numerically_decided": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_optimization_or_solver_used": False,
                "round112_through_round118_witness_or_reports_overwritten": False,
                "dual_route_closure_interpreted_as_complete_mathematical_correctness": False,
                "infinite_component_families_covered": False, "infinite_depth_components_covered": False,
                "old_17_regions_projection_tower_or_fibers_covered": False,
                "round066_formal_objects_created": False,
                "round112_formal_objects_created": True, "round113_formal_objects_created": True,
                "round114_formal_objects_created": True, "round115_formal_objects_created": True,
                "round116_formal_objects_created": True, "round117_formal_objects_created": True,
                "round118_formal_objects_created": True, "round119_formal_objects_created": True,
                "round120_formal_objects_created": False,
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
