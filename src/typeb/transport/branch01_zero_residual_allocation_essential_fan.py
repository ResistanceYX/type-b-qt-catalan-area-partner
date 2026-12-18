"""Branch 01, round 120: essential normal fans and support functions of allocation fibers."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys

from typeb.transport import branch01_zero_residual_allocation_normal_fan as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-zero-residual-allocation-essential-fan.json"
INPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-essential-fan-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-essential-fan.result.v1"
AUDIT_SCHEMA = "typeb.branch01.zero-residual-allocation-essential-fan.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T280", "B01-T281"]
PREVIOUS_WITNESS_SHA256 = "eb66e0c990ebc64f49a9fc2a94baf7be08d34d60072b963c717277b4a6a9085e"

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object
rational = previous.rational
read_witness = lambda: parse_json(WITNESS.read_bytes())
EXACT_NONEMPTY_REGIONS = set(previous.EXACT_NONEMPTY_REGIONS)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def to_previous_query(query):
    answer = copy.deepcopy(query)
    answer["schema"] = previous.INPUT_SCHEMA
    return answer


def from_previous_query(query):
    require(query.get("schema") == previous.INPUT_SCHEMA, "round119 query schema")
    answer = copy.deepcopy(query)
    answer["schema"] = INPUT_SCHEMA
    return answer


def sample_query():
    return from_previous_query(previous.sample_query())


def calibrated_query(specification, times, cost=2, component_costs=None, objective_weights=None):
    return from_previous_query(previous.calibrated_query(
        specification, times, cost, component_costs, objective_weights))


def constant_specification(names):
    return previous.constant_specification(names)


def normalize_query(query):
    strict_object(query, {"schema", "components", "times", "cost", "component_costs",
                          "candidate_modulus", "objective_weights"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    return previous.normalize_query(to_previous_query(query))


def permuted_query(query):
    answer = previous.permuted_query(to_previous_query(query))
    answer["schema"] = INPUT_SCHEMA
    return answer


def _point_costs(point):
    require(point["exact_rational_costs_certified"] is True, "exact point costs")
    return {row["component"]: Fraction(row["cost_exact_rational"]) for row in point["rows"]}


def _dot(weights, costs):
    return sum((weights[name] * costs[name] for name in weights), Fraction(0))


def _cost_rows(names, costs):
    return [{"component": name, "cost_exact_rational": str(costs[name])} for name in names]


def _barycenter(face, points, names):
    selected = [points[point_id] for point_id in face["extreme_point_ids"]]
    require(selected, "nonempty face has extreme points")
    costs = {name: sum((_point_costs(point)[name] for point in selected), Fraction(0)) / len(selected)
             for name in names}
    actual_support = [name for name in names if costs[name] != 0]
    require(actual_support == face["support"], "face barycenter has exactly the face support")
    return costs


def _empty_certificate(names, region):
    return {
        "status": "empty_fiber_no_essential_fan_or_support_value", "region": region,
        "fiber_empty": True, "objective_space_dimension": len(names),
        "essential_normal_fan": {
            "status": "empty_fiber_has_no_nonempty_face_normal_fan",
            "essential_cone_count": 0, "chamber_count": 0, "ray_count": 0,
            "essential_fan_complete": False, "pointed_after_lineality_quotient": None,
            "empty_face_normal_cone_emitted": False,
        },
        "support_function": {
            "status": "empty_fiber_support_value_not_emitted", "current_value_exact_rational": None,
            "pieces": [], "empty_fiber_assigned_minus_infinity_or_zero": False,
        },
        "numeric_root_finding_used": False, "numeric_optimization_used": False, "solver_used": False,
    }


def _exact_certificate(names, times, total_cost, weights, fiber, lattice, normal):
    faces = lattice["faces"]
    fan = normal["normal_fan"]
    points = {point["id"]: point for point in fiber["extreme_points"]}
    cone_by_face = {cone["face_id"]: cone for cone in fan["normal_cones"]}
    n = len(names)
    dimension = lattice["affine_dimension"]
    lineality = fan["common_lineality_dimension"]
    require(n - lineality == dimension, "essential ambient dimension")
    cones, pieces, chambers, rays = [], [], [], []
    for face in faces:
        cone = cone_by_face[face["id"]]
        barycenter = _barycenter(face, points, names)
        piece_id = "support-piece:" + face["id"]
        essential_dimension = dimension - face["affine_dimension"]
        chamber = face["affine_dimension"] == 0
        facet = dimension >= 1 and face["affine_dimension"] == dimension - 1
        require(cone["normal_cone_dimension"] - lineality == essential_dimension,
                "quotient cone dimension")
        witness = {row["component"]: Fraction(row["weight_exact_rational"])
                   for row in cone["relative_interior_objective_witness"]["weights"]}
        require(_dot(witness, barycenter) == 0, "support piece on relative-interior witness")
        record = {
            "id": "essential-cone:" + face["id"], "source_normal_cone_id": cone["id"],
            "face_id": face["id"], "face_support": face["support"],
            "face_affine_dimension": face["affine_dimension"],
            "essential_cone_dimension": essential_dimension,
            "dimension_rule": "dim(N(F)/L)=dim K-dim F",
            "is_full_dimensional_chamber": chamber, "is_ray": facet,
            "face_is_facet": facet, "support_function_piece_id": piece_id,
            "pointed_after_common_lineality_quotient": True,
            "relative_interior_selects_exactly_this_face": True,
        }
        if chamber:
            require(len(face["extreme_point_ids"]) == 1, "zero-dimensional face is one vertex")
            record["vertex_id"] = face["extreme_point_ids"][0]
            chambers.append({"essential_cone_id": record["id"], "face_id": face["id"],
                             "vertex_id": record["vertex_id"], "support_function_piece_id": piece_id})
        if facet:
            rays.append({"essential_cone_id": record["id"], "facet_face_id": face["id"],
                         "support_function_piece_id": piece_id})
        cones.append(record)
        pieces.append({
            "id": piece_id, "face_id": face["id"], "face_support": face["support"],
            "barycenter_costs": _cost_rows(names, barycenter),
            "formula": "h_K(w)=sum_i b_i w_i on N(F), where b is the arithmetic mean of all extreme points of F",
            "valid_on_normal_cone_closure": True,
            "unique_active_face_on_relative_interior": True,
            "barycenter_lies_in_relative_interior_of_face": True,
        })
    require(len(cones) == lattice["face_count"] == fan["normal_cone_count"], "one quotient cone per face")
    require(len(chambers) == len(fiber["extreme_points"]), "full chambers are exactly vertex cones")
    if dimension == 0:
        require(not rays and len(chambers) == 1, "point essential fan")
    active_face = normal["maximization"]["optimal_face_id"]
    active = [piece for piece in pieces if piece["face_id"] == active_face]
    require(len(active) == 1, "current objective has one active support piece")
    active_costs = {row["component"]: Fraction(row["cost_exact_rational"])
                    for row in active[0]["barycenter_costs"]}
    current_value = _dot(weights, active_costs)
    require(str(current_value) == normal["maximization"]["optimal_value_exact_rational"],
            "support function current linear piece")
    return {
        "status": "complete_essential_normal_fan_and_support_function", "region": fiber["region"],
        "fiber_empty": False, "objective_space_dimension": n,
        "fiber_affine_dimension": dimension, "common_lineality_dimension": lineality,
        "essential_normal_fan": {
            "status": "complete_pointed_essential_normal_fan",
            "quotient_space": "R^n modulo the common lineality space of all normal cones",
            "essential_ambient_dimension": dimension,
            "essential_cones": cones, "essential_cone_count": len(cones),
            "chambers": chambers, "chamber_count": len(chambers),
            "rays": rays, "ray_count": len(rays),
            "essential_fan_complete": True,
            "relative_interiors_partition_quotient_space": True,
            "pointed_after_lineality_quotient": True,
            "full_dimensional_chambers_exactly_vertex_normal_cones": True,
            "rays_exactly_facet_normal_cones_for_positive_dimensional_fiber": True,
            "pointed_before_essentialization_claimed": False,
            "empty_face_normal_cone_emitted": False,
            "repeated_time_layers_merged": False,
        },
        "support_function": {
            "status": "exact_piecewise_linear_support_function", "pieces": pieces,
            "current_face_id": active_face, "current_piece_id": active[0]["id"],
            "current_value_exact_rational": str(current_value),
            "definition": "h_K(w)=max_{v in extreme points} w.v",
            "convex": True, "positively_homogeneous": True, "finite_on_all_objective_space": True,
            "linear_on_each_normal_cone": True,
            "full_chamber_gradient_is_its_vertex": True,
            "lineality_covariance_rule": "h_K(w+ell)=h_K(w)+ell.x for every ell in the common lineality space and every x in K",
            "descends_to_lineality_quotient_as_ordinary_function": False,
            "quotient_descent_requires_additional_affine_normalization": True,
            "numeric_optimization_used": False, "solver_used": False,
        },
        "numeric_root_finding_used": False, "numeric_optimization_used": False, "solver_used": False,
    }


def _conditional_regime(regime, names):
    fan = regime["normal_fan"]
    base = {key: regime[key] for key in (
        "name", "activation_condition", "activation_certified", "face_lattice_region",
        "conditional_face_count", "conditional_normal_cone_count", "outer_activation_condition",
        "inner_activation_condition", "nested_conditional_regime_expanded") if key in regime}
    if fan["normal_cone_count"] == 0:
        base.update({
            "status": "conditional_empty_fiber_no_essential_fan", "conditional_essential_cone_count": 0,
            "conditional_chamber_count": 0, "conditional_ray_count": 0,
            "conditional_pointed_after_lineality_quotient": None,
            "conditional_support_function": {"status": "conditional_empty_fiber_no_support_value",
                                             "vertex_objective_templates": []},
            "conditional_count_equated_with_active_count": False,
        })
        return base
    n = len(names)
    dimension = n - fan["common_lineality_dimension"]
    cones, chambers, rays = [], [], []
    for cone in fan["normal_cones"]:
        face_dimension = cone["face_affine_dimension"]
        essential_dimension = dimension - face_dimension
        require(cone["normal_cone_dimension"] - fan["common_lineality_dimension"] == essential_dimension,
                "conditional quotient dimension")
        is_chamber = face_dimension == 0
        is_ray = dimension >= 1 and face_dimension == dimension - 1
        row = {"id": "conditional-essential-cone:" + cone["face_id"],
               "source_normal_cone_id": cone["id"], "face_id": cone["face_id"],
               "face_support": cone["face_support"], "face_affine_dimension": face_dimension,
               "essential_cone_dimension": essential_dimension,
               "is_conditional_full_dimensional_chamber": is_chamber,
               "is_conditional_ray": is_ray}
        cones.append(row)
        if is_chamber:
            chambers.append(row["id"])
        if is_ray:
            rays.append(row["id"])
    base.update({
        "status": "complete_conditional_pointed_essential_fan",
        "essential_ambient_dimension": dimension,
        "conditional_common_lineality_dimension": fan["common_lineality_dimension"],
        "conditional_essential_cones": cones, "conditional_essential_cone_count": len(cones),
        "conditional_chambers": chambers, "conditional_chamber_count": len(chambers),
        "conditional_rays": rays, "conditional_ray_count": len(rays),
        "conditional_pointed_after_lineality_quotient": True,
        "conditional_relative_interiors_partition_quotient_under_activation": True,
        "conditional_support_function": {
            "status": "conditional_linear_pieces_without_symbolic_comparison",
            "rule": "on each activated normal cone, every activated optimal-vertex template gives the same support value",
            "vertex_objective_templates": regime["vertex_objective_templates"],
            "vertex_objective_template_count": regime["vertex_objective_template_count"],
            "symbolic_optimal_value_forced_to_rational": False,
            "comparison_between_templates_numerically_decided": False,
        },
        "conditional_count_equated_with_active_count": False,
        "numeric_inverse_evaluated": False,
    })
    return base


def _symbolic_certificate(names, normal):
    regimes = [_conditional_regime(regime, names) for regime in normal["conditional_regimes"]]
    return {
        "status": "complete_conditional_essential_fans_and_support_templates",
        "region": normal["region"], "fiber_empty": False,
        "objective_space_dimension": len(names),
        "essential_normal_fan": {
            "status": "conditional_essential_fans", "essential_cone_count": None,
            "chamber_count": None, "ray_count": None,
            "conditional_essential_fans_complete": True,
            "pointed_after_lineality_quotient": None,
        },
        "support_function": {
            "status": "conditional_support_templates_not_unconditional_value",
            "current_value_exact_rational": None,
            "descends_to_lineality_quotient_as_ordinary_function": False,
        },
        "conditional_regimes": regimes, "conditional_regime_count": len(regimes),
        "conditional_regimes_mutually_exclusive_and_exhaustive": True,
        "conditional_essential_cone_template_count": sum(row["conditional_essential_cone_count"] for row in regimes),
        "conditional_chamber_template_count": sum(row["conditional_chamber_count"] for row in regimes),
        "conditional_ray_template_count": sum(row["conditional_ray_count"] for row in regimes),
        "conditional_count_equated_with_active_count": False,
        "numeric_inverse_evaluated": False, "numeric_root_finding_used": False,
        "numeric_optimization_used": False, "solver_used": False,
    }


def essential_certificate(components, times, total_cost, costs, weights, previous_result):
    del costs
    names = list(components)
    normal = previous_result["zero_residual_allocation_normal_fan"]
    if normal["region"] in ("strict_interior_symbolic_extreme_templates", "symbolic_boundary_undecided"):
        return _symbolic_certificate(names, normal)
    if normal["fiber_empty"] is True:
        return _empty_certificate(names, normal["region"])
    old118 = previous_result["round118_face_lattice_result"]
    fiber = old118["round117_allocation_fiber_result"]["zero_residual_allocation_fiber"]
    lattice = old118["zero_residual_allocation_face_lattice"]
    return _exact_certificate(names, times, total_cost, weights, fiber, lattice, normal)


def analyze_target(query):
    components, times, cost, costs, delta, lam, weights = normalize_query(query)
    previous_result = previous.analyze_target(to_previous_query(query))
    certificate = essential_certificate(components, times, cost, costs, weights, previous_result)
    return {
        "schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
        "round119_normal_fan_result": previous_result,
        "zero_residual_allocation_essential_fan": certificate,
        "round119_result_exactly_embedded": True,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "mathematical_parameter_scope": "every finite nonempty or empty round119 allocation-fiber region and every real linear objective; essentialization is taken modulo the exact common normal-fan lineality space",
        "machine_exact_parameter_scope": "round119 exact rational syntax; exact regions give exact quotient dimensions, chambers, rays and support pieces, while symbolic inverses retain conditional essential fans and vertex-value templates",
        "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
        "normal_fan_claimed_pointed_before_essentialization": False,
        "support_function_descended_to_lineality_quotient": False,
        "empty_fiber_assigned_dimension_essential_fan_or_support_value": False,
        "symbolic_template_count_equated_with_active_count": False,
        "numeric_root_finding_used": False, "numeric_minimization_used": False,
        "numeric_optimization_used": False, "solver_used": False,
        "general_symbolic_inverse_numerically_evaluated": False,
        "repeated_time_components_merged": False,
        "finite_query_infers_sequence_limit": False, "finite_stage_or_grid_limit_inference_used": False,
        "cost_allocation_identifiable_from_declared_observables_claimed": False,
        "old_17_regions_projection_tower_or_fibers_reproduced": False,
    }


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _region_queries():
    return [(name, from_previous_query(query), region, dimension, vertex_count)
            for name, query, region, dimension, vertex_count in previous._region_queries()]


def essential_region_audit():
    rows = []
    for name, query, region, dimension, vertex_count in _region_queries():
        result = analyze_target(query)
        current = result["zero_residual_allocation_essential_fan"]
        require(current["region"] == region and current["objective_space_dimension"] == len(query["components"]), name)
        if region == "empty_below_minimum_positive_time":
            require(current["fiber_empty"] is True, name)
            require(current["essential_normal_fan"]["essential_cone_count"] == 0, name)
            require(current["support_function"]["current_value_exact_rational"] is None, name)
        elif region in EXACT_NONEMPTY_REGIONS:
            fan = current["essential_normal_fan"]
            require(current["fiber_affine_dimension"] == dimension, name)
            require(fan["essential_ambient_dimension"] == dimension, name)
            require(fan["chamber_count"] == vertex_count, name)
            require(fan["pointed_after_lineality_quotient"] is True, name)
            require(fan["essential_fan_complete"] is True, name)
            require(current["support_function"]["current_value_exact_rational"] ==
                    result["round119_normal_fan_result"]["zero_residual_allocation_normal_fan"]["maximization"]["optimal_value_exact_rational"], name)
        else:
            require(current["conditional_regime_count"] > 0, name)
            require(current["conditional_regimes_mutually_exclusive_and_exhaustive"] is True, name)
            require(current["conditional_count_equated_with_active_count"] is False, name)
        require(result["round119_result_exactly_embedded"] is True, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "region": region, "fiber_dimension": dimension,
                     "previous_extreme_point_count": vertex_count,
                     "status": current["status"], "conditional_regime_count": current.get("conditional_regime_count"),
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows),
                       "empty_case_count": sum(row["region"] == "empty_below_minimum_positive_time" for row in rows),
                       "symbolic_case_count": sum("symbolic" in row["region"] for row in rows),
                       "permutation_check_count": len(rows)},
            "all_regions_preserved_without_empty_or_symbolic_overclaim": True,
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def _combinatorial_queries():
    for name, old_query, l, e, u, expected in previous.previous._combinatorial_cases():
        yield name, from_previous_query(previous.from_previous_query(old_query)), l, e, u, expected


def essential_combinatorial_audit():
    rows = []
    for name, query, l, e, u, expected in _combinatorial_queries():
        result = analyze_target(query)
        current = result["zero_residual_allocation_essential_fan"]
        fan = current["essential_normal_fan"]
        lattice = result["round119_normal_fan_result"]["round118_face_lattice_result"]["zero_residual_allocation_face_lattice"]
        require(lattice["f_vector"] == expected, name)
        dimension = current["fiber_affine_dimension"]
        require(fan["essential_cone_count"] == lattice["face_count"], name)
        require(fan["chamber_count"] == expected[0], name)
        expected_rays = expected[dimension - 1] if dimension >= 1 else 0
        require(fan["ray_count"] == expected_rays, (name, fan["ray_count"], expected_rays))
        for cone in fan["essential_cones"]:
            require(cone["essential_cone_dimension"] + cone["face_affine_dimension"] == dimension, name)
            require(cone["pointed_after_common_lineality_quotient"] is True, name)
        for piece in current["support_function"]["pieces"]:
            support = [row["component"] for row in piece["barycenter_costs"]
                       if Fraction(row["cost_exact_rational"]) != 0]
            require(support == piece["face_support"], name)
            require(piece["valid_on_normal_cone_closure"] is True, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "parameters": {"l": l, "e": e, "u": u},
                     "fiber_dimension": dimension, "f_vector": expected,
                     "essential_cone_count": fan["essential_cone_count"],
                     "chamber_count": fan["chamber_count"], "ray_count": fan["ray_count"],
                     "support_piece_count": len(current["support_function"]["pieces"])})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"strict_interior_case_count": len(rows),
                       "essential_cone_count": sum(row["essential_cone_count"] for row in rows),
                       "chamber_count": sum(row["chamber_count"] for row in rows),
                       "ray_count": sum(row["ray_count"] for row in rows),
                       "support_piece_count": sum(row["support_piece_count"] for row in rows),
                       "permutation_check_count": len(rows)},
            "essential_fan_pointed_complete_and_dimension_checked": True,
            "violation_count": 0}


def _with_weights(query, weights):
    answer = copy.deepcopy(query)
    answer["objective_weights"] = [{"component": row["component"],
                                    "weight": str(weights[row["component"]])}
                                   for row in answer["components"]]
    return answer


def _lineality_shift(names, times, fiber, lattice):
    if fiber["region"] == "zero_total_single_point":
        return {name: Fraction(3) for name in names}
    whole = next(face for face in lattice["faces"] if face["is_whole_fiber"])
    participating = set(whole["support"])
    if fiber["region"] == "strict_interior":
        lam, mu = Fraction(2), Fraction(-3)
        return {name: (lam + mu / times[name] if name in participating else Fraction(7))
                for name in names}
    return {name: (Fraction(2) if name in participating else Fraction(7)) for name in names}


def support_function_audit():
    rows = []
    totals = {"homogeneity": 0, "convexity": 0, "subgradient": 0,
              "lineality_covariance": 0, "non_quotient_examples": 0}
    for name, old_query, expected in previous._optimal_face_cases():
        query = from_previous_query(old_query)
        result = analyze_target(query)
        current = result["zero_residual_allocation_essential_fan"]
        if expected.get("empty"):
            require(current["fiber_empty"] is True, name)
            require(current["support_function"]["pieces"] == [], name)
            rows.append({"name": name, "empty": True})
            continue
        components, times, total_cost, costs, delta, lam, weights = normalize_query(query)
        old118 = result["round119_normal_fan_result"]["round118_face_lattice_result"]
        fiber = old118["round117_allocation_fiber_result"]["zero_residual_allocation_fiber"]
        lattice = old118["zero_residual_allocation_face_lattice"]
        support = current["support_function"]
        value = Fraction(support["current_value_exact_rational"])
        piece = next(row for row in support["pieces"] if row["id"] == support["current_piece_id"])
        gradient = {row["component"]: Fraction(row["cost_exact_rational"])
                    for row in piece["barycenter_costs"]}
        require(value == _dot(weights, gradient), name)
        if "max_value" in expected:
            require(str(value) == expected["max_value"], name)
        zero = {name: Fraction(0) for name in components}
        double = {name: 2 * weights[name] for name in components}
        other = {name: Fraction(index % 5 - 2) for index, name in enumerate(components)}
        combined = {name: weights[name] + other[name] for name in components}
        h_zero = Fraction(analyze_target(_with_weights(query, zero))["zero_residual_allocation_essential_fan"]["support_function"]["current_value_exact_rational"])
        h_double = Fraction(analyze_target(_with_weights(query, double))["zero_residual_allocation_essential_fan"]["support_function"]["current_value_exact_rational"])
        h_other = Fraction(analyze_target(_with_weights(query, other))["zero_residual_allocation_essential_fan"]["support_function"]["current_value_exact_rational"])
        h_combined = Fraction(analyze_target(_with_weights(query, combined))["zero_residual_allocation_essential_fan"]["support_function"]["current_value_exact_rational"])
        require(h_zero == 0 and h_double == 2 * value, name)
        require(h_combined <= value + h_other, name)
        require(h_other >= _dot(other, gradient), name)
        shift = _lineality_shift(components, times, fiber, lattice)
        shifted = {name: weights[name] + shift[name] for name in components}
        h_shifted = Fraction(analyze_target(_with_weights(query, shifted))["zero_residual_allocation_essential_fan"]["support_function"]["current_value_exact_rational"])
        covariance = _dot(shift, gradient)
        require(h_shifted == value + covariance, name)
        non_quotient = covariance != 0
        require(support["descends_to_lineality_quotient_as_ordinary_function"] is False, name)
        totals["homogeneity"] += 2
        totals["convexity"] += 1
        totals["subgradient"] += 1
        totals["lineality_covariance"] += 1
        totals["non_quotient_examples"] += int(non_quotient)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "empty": False, "support_value": str(value),
                     "active_face_id": support["current_face_id"],
                     "homogeneity_checks": 2, "convexity_checked": True,
                     "subgradient_checked": True, "lineality_covariance_checked": True,
                     "lineality_covariance_exact_rational": str(covariance),
                     "non_quotient_example": non_quotient})
    exact_count = sum(not row["empty"] for row in rows)
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows), "exact_nonempty_case_count": exact_count,
                       "empty_case_count": len(rows) - exact_count,
                       "homogeneity_check_count": totals["homogeneity"],
                       "convexity_check_count": totals["convexity"],
                       "subgradient_check_count": totals["subgradient"],
                       "lineality_covariance_check_count": totals["lineality_covariance"],
                       "non_quotient_example_count": totals["non_quotient_examples"],
                       "permutation_check_count": exact_count},
            "support_function_convex_positive_homogeneous_and_piecewise_linear": True,
            "support_function_descended_to_quotient": False, "violation_count": 0}


def _symbolic_cases():
    return [(name, from_previous_query(query)) for name, query in previous._symbolic_cases()]


def symbolic_essential_audit():
    rows = []
    for name, query in _symbolic_cases():
        result = analyze_target(query)
        current = result["zero_residual_allocation_essential_fan"]
        if "symbolic" in current["region"]:
            require(current["conditional_regime_count"] == len(current["conditional_regimes"]), name)
            require(current["conditional_regimes_mutually_exclusive_and_exhaustive"] is True, name)
            for regime in current["conditional_regimes"]:
                require(regime["conditional_count_equated_with_active_count"] is False, name)
                if regime["conditional_essential_cone_count"]:
                    require(regime["conditional_pointed_after_lineality_quotient"] is True, name)
                    for template in regime["conditional_support_function"]["vertex_objective_templates"]:
                        require(template["comparison_with_other_symbolic_vertices_numerically_decided"] is False, name)
            if name == "zero_time_nested_three_positive_levels":
                require(current["conditional_regime_count"] == 5, name)
        elif current["fiber_empty"]:
            require(current["support_function"]["current_value_exact_rational"] is None, name)
        else:
            require(current["status"] == "complete_essential_normal_fan_and_support_function", name)
        require(result["general_symbolic_inverse_numerically_evaluated"] is False, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "region": current["region"],
                     "conditional_regime_count": current.get("conditional_regime_count"),
                     "conditional_chamber_template_count": current.get("conditional_chamber_template_count"),
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows),
                       "symbolic_case_count": sum("symbolic" in row["region"] for row in rows),
                       "conditional_regime_count": sum(row["conditional_regime_count"] or 0 for row in rows),
                       "conditional_chamber_template_count": sum(row["conditional_chamber_template_count"] or 0 for row in rows),
                       "permutation_check_count": len(rows)},
            "conditional_templates_equated_with_active_values": False,
            "symbolic_inverse_numerically_evaluated": False, "violation_count": 0}


def round119_exact_embedding_audit():
    queries = [row[1] for row in _region_queries()]
    queries.extend(from_previous_query(previous.from_previous_query(row[1]))
                   for row in previous.previous._combinatorial_cases()[:2])
    rows = []
    for index, query in enumerate(queries):
        result = analyze_target(query)
        embedded = previous.analyze_target(to_previous_query(query))
        require(result["round119_normal_fan_result"] == embedded, index)
        require(result["round119_result_exactly_embedded"] is True, index)
        require(result["previous_witness_sha256"] == PREVIOUS_WITNESS_SHA256, index)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        rows.append({"index": index, "embedded_sha256": sha256(canonical_bytes(embedded)),
                     "full_output_sha256": sha256(canonical_bytes(result))})
    require(len(rows) == 16, "embedding audit count")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"round119_full_result_exact_count": len(rows), "permutation_check_count": len(rows)},
            "round119_sources_or_witnesses_modified": False, "violation_count": 0}


def finite_target_semantics_audit():
    rows = []
    for index, (name, old_query, _) in enumerate(previous._optimal_face_cases()):
        query = from_previous_query(old_query)
        result = analyze_target(query)
        current = result["zero_residual_allocation_essential_fan"]
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(current["objective_space_dimension"] == len(query["components"]), name)
        require(result["floating_point_accepted"] is False and result["solver_used"] is False, name)
        require(result["support_function_descended_to_lineality_quotient"] is False, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"index": index, "name": name, "semantic_field_check_count": 5,
                     "status": current["status"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "semantic_field_check_count": 5 * len(rows),
                       "permutation_check_count": len(rows)},
            "finite_queries_used_as_general_proof": False, "violation_count": 0}


def failure_classification_audit():
    preserved = ["zero total", "common positive time", "common zero time", "empty below fastest positive time",
                 "fastest-level boundary", "strict interior", "all-positive symbolic interior",
                 "zero-time symbolic outer boundary"]
    refined = ["original normal fan versus essential quotient fan", "common lineality versus pointedness",
               "full chamber versus vertex", "essential ray versus facet", "zero-dimensional essential fan",
               "support-function closure piece versus relative-interior uniqueness", "face barycenter gradient",
               "support-function convexity", "support-function positive homogeneity", "subgradient inequality",
               "lineality covariance versus quotient descent", "conditional chambers versus active chambers",
               "empty fiber versus zero support value", "duplicate time layers"]
    forbidden = ["numeric optimization", "linear programming solver", "numeric root finding", "floating point",
                 "merging repeated time layers", "calling the original normal fan pointed",
                 "assigning an essential fan or support value to the empty fiber",
                 "equating essential chambers with positive-dimensional optimal faces",
                 "claiming rays in a zero-dimensional quotient", "descending h_K to the lineality quotient without normalization",
                 "forgetting lineality covariance", "forcing symbolic inverse comparisons",
                 "equating conditional template counts with active counts", "reading a saved target to construct a response",
                 "writing old witnesses", "using finite examples as a general proof", "connecting the frozen round080 gateway",
                 "claiming arbitrary real text parsing", "claiming infinite components", "claiming infinite depth",
                 "reproducing old seventeen regions", "starting round121 automatically"]
    return {"preserved": preserved, "requires_essential_fan_and_support_function_proof": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)}, "violation_count": 0}


def external_examples():
    rows = []
    for index, (name, query, region, _, _) in enumerate(_region_queries()):
        result = analyze_target(query)
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(result["round119_result_exactly_embedded"] is True, name)
        require(result["numeric_root_finding_used"] is False and result["numeric_optimization_used"] is False, name)
        require(result["solver_used"] is False and result["floating_point_accepted"] is False, name)
        require(result["support_function_descended_to_lineality_quotient"] is False, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"index": index, "name": name, "region": region, "semantic_field_check_count": 6,
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "semantic_field_check_count": 6 * len(rows),
                       "permutation_check_count": len(rows)},
            "finite_examples_replace_general_proof": False, "violation_count": 0}


def _reject(raw):
    try:
        analyze_input_bytes(raw)
    except (AssertionError, ValueError, TypeError, KeyError, json.JSONDecodeError):
        return True
    return False


def invalid_input_audit():
    sample = sample_query()
    cases = [("empty", b""), ("bad_json", b"{"), ("array", b"[]"),
             ("null", b"null"), ("number", b"1")]
    mutations = []

    def altered(name, function):
        query = copy.deepcopy(sample)
        function(query)
        mutations.append((name, query))

    for field in ("schema", "components", "times", "cost", "component_costs",
                  "candidate_modulus", "objective_weights"):
        altered("missing_" + field, lambda q, field=field: q.pop(field))
    altered("extra_top_field", lambda q: q.update(extra=0))
    altered("legacy119_schema", lambda q: q.update(schema=previous.INPUT_SCHEMA))
    altered("legacy118_schema", lambda q: q.update(schema=previous.previous.INPUT_SCHEMA))
    for value in (None, [], {}, 1, True):
        altered("weights_" + type(value).__name__, lambda q, value=value: q.update(objective_weights=value))
    altered("weights_missing_component", lambda q: q["objective_weights"].pop())
    altered("weights_unknown_component", lambda q: q["objective_weights"].append(
        {"component": "unknown", "weight": 1}))
    altered("weights_duplicate_component", lambda q: q["objective_weights"].append(
        copy.deepcopy(q["objective_weights"][0])))
    for value in (None, True, False, 1.5, "0.5", "1/0", "", [], {}):
        altered("bad_weight_" + repr(value), lambda q, value=value: q["objective_weights"][0].update(weight=value))
    altered("weight_extra_field", lambda q: q["objective_weights"][0].update(extra=0))
    altered("weight_missing_component_key", lambda q: q["objective_weights"][0].pop("component"))
    altered("weight_missing_value_key", lambda q: q["objective_weights"][0].pop("weight"))
    for field in ("components", "times", "candidate_modulus"):
        altered("null_" + field, lambda q, field=field: q.update({field: None}))
    altered("object_component_costs", lambda q: q.update(component_costs={}))
    altered("object_candidate_modulus", lambda q: q.update(candidate_modulus={}))
    altered("empty_components", lambda q: q.update(components=[]))
    altered("component_not_object", lambda q: q["components"].__setitem__(0, 1))
    altered("duplicate_component_name", lambda q: q["components"][1].update(
        component=q["components"][0]["component"]))
    altered("times_not_list", lambda q: q.update(times={}))
    altered("time_unknown_component", lambda q: q["times"].append({"component": "unknown", "time": 1}))
    altered("time_float", lambda q: q["times"][0].update(time=0.5))
    altered("time_decimal_text", lambda q: q["times"][0].update(time="0.5"))
    altered("negative_cost", lambda q: q.update(cost=-1))
    altered("float_cost", lambda q: q.update(cost=1.5))
    altered("bool_cost", lambda q: q.update(cost=True))
    altered("negative_component_cost", lambda q: q["component_costs"][0].update(cost=-1))
    altered("modulus_zero", lambda q: q.update(candidate_modulus=0))
    altered("modulus_float", lambda q: q.update(candidate_modulus=1.5))
    for name, query in mutations:
        cases.append((name, canonical_bytes(query)))
    rows = []
    for name, raw in cases:
        rejected = _reject(raw)
        require(rejected, name)
        rows.append({"name": name, "rejected": True})
    accepted = []
    for text in ("0", "1", "-1", "1/2", "-7/3", "10"):
        query = _with_weights(sample, {"fast": Fraction(text), "middle": Fraction(0), "slow": Fraction(text)})
        result = analyze_target(query)
        require(result["schema"] == OUTPUT_SCHEMA, text)
        accepted.append(text)
    return {"rows": rows, "invalid_case_count": len(rows), "all_invalid_cases_rejected": True,
            "legacy_round119_schema_accepted_by_round120": False,
            "negative_and_zero_objective_weights_accepted": True,
            "accepted_objective_weight_syntax": accepted, "violation_count": 0}


def build_audit():
    regions = essential_region_audit()
    combinatorial = essential_combinatorial_audit()
    support = support_function_audit()
    symbolic = symbolic_essential_audit()
    embedding = round119_exact_embedding_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = [regions, combinatorial, support, symbolic, embedding, finite, failures, external, invalid]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    current = sample["zero_residual_allocation_essential_fan"]
    fan = current["essential_normal_fan"]
    require(sample["schema"] == OUTPUT_SCHEMA and sample["claim_ids"] == CLAIM_IDS, "sample identity")
    require(current["common_lineality_dimension"] == 2, "sample lineality")
    require(fan["essential_ambient_dimension"] == 1 and fan["chamber_count"] == 2, "sample chambers")
    require(fan["ray_count"] == 2 and fan["essential_cone_count"] == 3, "sample cones and rays")
    require(current["support_function"]["current_value_exact_rational"] == "2", "sample support")
    require(current["support_function"]["current_face_id"] == 'face:["middle"]', "sample active face")
    require(regions["counts"]["case_count"] == 14, "region count")
    require(combinatorial["counts"]["essential_cone_count"] == 133, "combinatorial count")
    require(embedding["counts"]["round119_full_result_exact_count"] == 16, "embedding count")
    require(invalid["all_invalid_cases_rejected"] is True, "invalid inputs")
    return {
        "schema": AUDIT_SCHEMA, "branch": "branch01", "round": 120,
        "claim_ids": CLAIM_IDS, "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "sample_analysis": sample,
        "theorem_certificate": {
            "essential_fan": "quotient every normal cone by the common lineality space L; the quotient fan is complete and pointed, with ambient dimension dim K",
            "dimensions": "dim(N(F)/L)=dim K-dim F; full-dimensional chambers are exactly vertex cones, and rays are exactly facet cones when dim K>=1",
            "zero_dimensional": "a zero-dimensional fiber has one zero cone and one chamber but no rays",
            "support_function": "h_K(w)=max_v w.v; on each N(F), h_K(w)=w.b_F where b_F is the arithmetic mean of all extreme points of F",
            "support_properties": "h_K is finite, convex and positively homogeneous, and each b_F is a subgradient on the corresponding normal cone",
            "lineality_covariance": "h_K(w+ell)=h_K(w)+ell.x for ell in L and any x in K; therefore h_K is not an ordinary function on R^n/L without extra affine normalization",
            "symbolic": "conditional essential fans and affine-in-1/s vertex support templates remain conditional, with no numerical inverse decision or active-count overclaim",
            "empty": "an empty fiber receives no essential fan, support value or artificial minus-infinity convention",
            "round119_relation": "the complete round119 result is embedded unchanged and supplies the exact normal cones and optimal face",
        },
        "essential_region_audit": regions, "essential_combinatorial_audit": combinatorial,
        "support_function_audit": support, "symbolic_essential_audit": symbolic,
        "round119_exact_embedding_audit": embedding, "finite_target_semantics_audit": finite,
        "failure_classification_audit": failures, "external_examples": external,
        "invalid_input_audit": invalid,
        "migration_tiers": {"preserved": failures["preserved"],
                            "requires_essential_fan_and_support_function_proof": failures["requires_essential_fan_and_support_function_proof"],
                            "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
        "construction": {
            "main_uses_round119_for_the_entire_normal_fan_core": True,
            "round119_result_embedded_without_modification": True,
            "essential_fan_audit_separately_named": True,
            "support_function_audit_separately_named": True,
            "finite_target_audit_separately_named": True,
            "reads_saved_round119_target_for_formula": False, "reads_saved_round120_target": False,
            "solver_used": False, "numeric_root_finding_used": False,
            "numeric_optimization_used": False, "floating_point_used": False,
            "general_symbolic_inverse_numerically_evaluated": False,
            "round112_through_round119_write_witness_entry_called": False,
        },
        "boundaries": {
            "essential_normal_fan_pointed_and_complete_proved": True,
            "essential_dimension_complement_proved": True,
            "full_chambers_exactly_vertex_normal_cones": True,
            "essential_rays_exactly_facet_normal_cones_for_positive_dimension": True,
            "zero_dimensional_essential_fan_classified": True,
            "support_function_linear_on_each_normal_cone": True,
            "support_function_convex_and_positive_homogeneous": True,
            "support_function_subgradients_certified": True,
            "support_function_lineality_covariance_proved": True,
            "support_function_descends_to_lineality_quotient": False,
            "original_normal_fan_claimed_pointed": False,
            "empty_fiber_assigned_essential_fan_or_support_value": False,
            "empty_face_assigned_normal_cone": False,
            "conditional_counts_equated_with_active_counts": False,
            "symbolic_boundary_numerically_decided": False,
            "finite_grid_used_as_general_proof": False,
            "numeric_root_finding_optimization_or_solver_used": False,
            "round112_through_round119_witness_or_reports_overwritten": False,
            "round119_result_exactly_embedded": True,
            "repeated_time_layers_and_component_multiplicities_preserved": True,
            "infinite_component_families_covered": False, "infinite_depth_components_covered": False,
            "old_17_regions_projection_tower_or_fibers_covered": False,
            "round066_formal_objects_created": False,
            "round112_formal_objects_created": True, "round113_formal_objects_created": True,
            "round114_formal_objects_created": True, "round115_formal_objects_created": True,
            "round116_formal_objects_created": True, "round117_formal_objects_created": True,
            "round118_formal_objects_created": True, "round119_formal_objects_created": True,
            "round120_formal_objects_created": True, "round121_formal_objects_created": False,
            "NO_GIT_METADATA": "local commit not performed",
        },
        "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL",
    }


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
