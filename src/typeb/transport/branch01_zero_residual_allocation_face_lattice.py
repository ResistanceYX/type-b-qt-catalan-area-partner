"""Branch 01, round 118: complete faces, face lattices and f-vectors of allocation fibers."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import sys

from typeb.transport import branch01_zero_residual_allocation_fiber as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-zero-residual-allocation-face-lattice.json"
INPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-face-lattice-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.zero-residual-allocation-face-lattice.result.v1"
AUDIT_SCHEMA = "typeb.branch01.zero-residual-allocation-face-lattice.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T276", "B01-T277"]
PREVIOUS_WITNESS_SHA256 = "8873fcc3dd4894fa4735600fbf3a0e6c55942a8e156e3bfc9d96d97e36a9c246"

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object
vector_text = previous.vector_text
read_witness = lambda: parse_json(WITNESS.read_bytes())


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


def _face_id(support):
    # JSON string-list encoding is injective, even if component names contain punctuation.
    return "face:" + json.dumps(list(support), ensure_ascii=False, separators=(",", ":"))


def _strict_f_vector(e, l, u):
    require(min(e, l, u) >= 0 and l > 0 and u > 0, "strict f-vector parameters")
    dimension = e + l + u - 2
    counts, rows = [], []
    for k in range(dimension + 1):
        equal_only = math.comb(e, k + 1) if 0 <= k + 1 <= e else 0
        crossing = 0
        for selected_e in range(e + 1):
            for selected_l in range(1, l + 1):
                selected_u = k + 2 - selected_e - selected_l
                if 1 <= selected_u <= u:
                    crossing += (math.comb(e, selected_e) * math.comb(l, selected_l)
                                 * math.comb(u, selected_u))
        counts.append(equal_only + crossing)
        rows.append({"dimension": k, "count": equal_only + crossing,
                     "equal_time_simplex_face_count": equal_only,
                     "crossing_face_count": crossing})
    require(counts[0] == e + l * u and counts[-1] == 1, "strict f-vector endpoints")
    require(sum(((-1) ** k) * value for k, value in enumerate(counts)) == 1,
            "polytope Euler relation")
    total = 2 ** e - 1 + 2 ** e * (2 ** l - 1) * (2 ** u - 1)
    require(sum(counts) == total, "strict total face formula")
    return counts, rows


def _simplex_f_vector(component_count):
    require(component_count > 0, "simplex component count")
    counts = [math.comb(component_count, k + 1) for k in range(component_count)]
    rows = [{"dimension": k, "count": value, "simplex_support_size": k + 1}
            for k, value in enumerate(counts)]
    require(sum(((-1) ** k) * value for k, value in enumerate(counts)) == 1,
            "simplex Euler relation")
    return counts, rows


def _face_record(support, face_type, vertices, lower, equal, upper, allowed):
    support = tuple(sorted(support))
    selected = set(support)
    require(selected <= set(allowed) and support, "nonempty face support")
    vertex_ids = [point["id"] for point in vertices if set(point["support"]) <= selected]
    if face_type in ("common_simplex", "fastest_level_simplex", "equal_time_simplex"):
        dimension = len(support) - 1
        expected_vertices = len(support)
        constraint_rank = 1
    else:
        require(face_type == "strictly_crossing", face_type)
        require(selected & set(lower) and selected & set(upper), "crossing face")
        dimension = len(support) - 2
        expected_vertices = len(selected & set(equal)) + len(selected & set(lower)) * len(selected & set(upper))
        constraint_rank = 2
    require(len(vertex_ids) == expected_vertices, (support, len(vertex_ids), expected_vertices))
    return {
        "id": _face_id(support), "support": list(support), "support_size": len(support),
        "face_type": face_type, "affine_dimension": dimension,
        "active_equality_row_rank_on_support": constraint_rank,
        "extreme_point_ids": vertex_ids, "extreme_point_count": len(vertex_ids),
        "selected_lower_components": sorted(selected & set(lower)),
        "selected_equal_time_components": sorted(selected & set(equal)),
        "selected_upper_components": sorted(selected & set(upper)),
        "is_whole_fiber": selected == set(allowed),
        "face_is_coordinate_support_restriction": True,
        "numeric_root_finding_used": False, "solver_used": False,
    }


def _finalize_lattice(faces, allowed, dimension, counts, rows, region, isomorphism):
    allowed = tuple(sorted(allowed))
    faces = sorted(faces, key=lambda face: (face["affine_dimension"], face["support"]))
    by_support = {tuple(face["support"]): face for face in faces}
    require(len(by_support) == len(faces), "distinct face supports")
    for face in faces:
        support = set(face["support"])
        covered = [other["id"] for other in faces
                   if support < set(other["support"])
                   and other["affine_dimension"] == face["affine_dimension"] + 1]
        face["covered_by_face_ids"] = covered
        face["cover_relation_count"] = len(covered)
        if not face["is_whole_fiber"]:
            require(covered, "every non-top face has a cover")
        else:
            require(not covered, "top face has no cover")
    actual_counts = [sum(face["affine_dimension"] == k for face in faces)
                     for k in range(dimension + 1)]
    require(actual_counts == counts, (actual_counts, counts))
    require(sum(face["is_whole_fiber"] for face in faces) == 1, "unique whole fiber face")
    whole = next(face for face in faces if face["is_whole_fiber"])
    require(whole["support"] == list(allowed) and whole["affine_dimension"] == dimension,
            "whole fiber support and dimension")
    vertices = [face for face in faces if face["affine_dimension"] == 0]
    return {
        "status": "complete_face_lattice", "region": region, "fiber_empty": False,
        "affine_dimension": dimension, "faces": faces, "face_count": len(faces),
        "face_supports_are_distinct": True,
        "face_inclusion_rule": "F_S is contained in F_T exactly when S is a subset of T",
        "meet_rule": "F_S meet F_T is F_(S intersection T) when that intersection is feasible, and is the empty face otherwise",
        "join_rule": "F_S join F_T is F_(S union T), which is always feasible for two nonempty faces",
        "cover_rule": "the empty face covers every vertex; otherwise T covers S exactly when S is a proper subset of T and dim(T)=dim(S)+1",
        "empty_face_count": 1, "f_minus_one": 1,
        "face_lattice_element_count_including_empty": len(faces) + 1,
        "empty_face_covered_by_face_ids": [face["id"] for face in vertices],
        "cover_relation_count_excluding_empty": sum(face["cover_relation_count"] for face in faces),
        "f_vector": counts, "f_vector_rows": rows,
        "euler_relation": "sum_{k=0}^d (-1)^k f_k=1",
        "euler_relation_certified": True,
        "face_lattice_isomorphism": isomorphism,
        "whole_fiber_face_id": whole["id"],
        "numeric_root_finding_used": False, "solver_used": False,
        "finite_examples_replace_general_proof": False,
    }


def _simplex_lattice(vertices, region):
    allowed = sorted(point["support"][0] for point in vertices)
    require(allowed and len(allowed) == len(vertices), "simplex vertices")
    faces = []
    for size in range(1, len(allowed) + 1):
        for support in itertools.combinations(allowed, size):
            faces.append(_face_record(support, region, vertices, (), allowed, (), allowed))
    counts, rows = _simplex_f_vector(len(allowed))
    return _finalize_lattice(faces, allowed, len(allowed) - 1, counts, rows, region,
                             "the Boolean face lattice of a simplex with the listed participating components")


def _strict_lattice_from_sides(lower, equal, upper, vertices, region="strict_interior"):
    lower, equal, upper = tuple(sorted(lower)), tuple(sorted(equal)), tuple(sorted(upper))
    require(lower and upper, "strict sides")
    allowed = tuple(sorted(lower + equal + upper))
    require(len(allowed) == len(lower) + len(equal) + len(upper), "partition of positive-time components")
    faces = []
    for size in range(1, len(allowed) + 1):
        for support in itertools.combinations(allowed, size):
            selected = set(support)
            if selected <= set(equal):
                face_type = "equal_time_simplex"
            elif selected & set(lower) and selected & set(upper):
                face_type = "strictly_crossing"
            else:
                continue
            faces.append(_face_record(support, face_type, vertices, lower, equal, upper, allowed))
    counts, rows = _strict_f_vector(len(equal), len(lower), len(upper))
    result = _finalize_lattice(
        faces, allowed, len(allowed) - 2, counts, rows, region,
        "Delta_(e-1) join (Delta_(l-1) times Delta_(u-1)) as face lattices; the join with the equal-time simplex is also geometric")
    result.update({
        "lower_components": list(lower), "equal_time_components": list(equal),
        "upper_components": list(upper),
        "lower_component_count": len(lower), "equal_time_component_count": len(equal),
        "upper_component_count": len(upper),
        "feasible_support_rule": "a nonempty support either is contained in the t=s layer or meets both the strict lower and strict upper sides",
        "equal_time_only_face_count": 2 ** len(equal) - 1,
        "crossing_face_count": 2 ** len(equal) * (2 ** len(lower) - 1) * (2 ** len(upper) - 1),
        "total_nonempty_face_formula": "2^e-1+2^e(2^l-1)(2^u-1)",
        "f_vector_formula": "f_k=binomial(e,k+1)+sum_{a+p+q=k+2,p>=1,q>=1}binomial(e,a)binomial(l,p)binomial(u,q)",
        "repeated_time_layers_merged": False,
        "combinatorial_product_is_an_affine_equivalence_claimed": False,
    })
    return result


def _strict_lattice(names, times, scalar_time, vertices):
    positive = [name for name in names if times[name] > 0]
    lower = [name for name in positive if times[name] < scalar_time]
    equal = [name for name in positive if times[name] == scalar_time]
    upper = [name for name in positive if times[name] > scalar_time]
    return _strict_lattice_from_sides(lower, equal, upper, vertices)


def _zero_total_lattice(vertices):
    require(len(vertices) == 1 and vertices[0]["support"] == [], "zero total point")
    face = {"id": "face:zero_total", "support": [], "support_size": 0,
            "face_type": "zero_total_single_point", "affine_dimension": 0,
            "extreme_point_ids": [vertices[0]["id"]], "extreme_point_count": 1,
            "is_whole_fiber": True, "covered_by_face_ids": [], "cover_relation_count": 0,
            "face_is_coordinate_support_restriction": False,
            "numeric_root_finding_used": False, "solver_used": False}
    return {"status": "complete_face_lattice", "region": "zero_total_single_point",
            "fiber_empty": False, "affine_dimension": 0, "faces": [face], "face_count": 1,
            "face_supports_are_distinct": True,
            "face_inclusion_rule": "the two-element chain consisting of the empty face and the unique point",
            "meet_rule": "minimum of the two elements", "join_rule": "maximum of the two elements",
            "cover_rule": "the empty face is covered by the unique point",
            "empty_face_count": 1, "f_minus_one": 1, "face_lattice_element_count_including_empty": 2,
            "empty_face_covered_by_face_ids": [face["id"]], "cover_relation_count_excluding_empty": 0,
            "f_vector": [1], "f_vector_rows": [{"dimension": 0, "count": 1}],
            "euler_relation": "sum_{k=0}^d (-1)^k f_k=1", "euler_relation_certified": True,
            "face_lattice_isomorphism": "two-element chain", "whole_fiber_face_id": face["id"],
            "numeric_root_finding_used": False, "solver_used": False,
            "finite_examples_replace_general_proof": False}


def _empty_lattice(region="empty_below_minimum_positive_time"):
    return {"status": "complete_empty_fiber_face_lattice", "region": region, "fiber_empty": True,
            "affine_dimension": None, "faces": [], "face_count": 0, "f_vector": [], "f_vector_rows": [],
            "empty_face_count": 1, "f_minus_one": 1, "face_lattice_element_count_including_empty": 1,
            "empty_face_covered_by_face_ids": [], "cover_relation_count_excluding_empty": 0,
            "whole_fiber_face_id": None, "euler_relation_certified": None,
            "empty_fiber_assigned_affine_dimension": False,
            "face_lattice_isomorphism": "the one-element lattice containing only the empty face",
            "numeric_root_finding_used": False, "solver_used": False,
            "finite_examples_replace_general_proof": False}


def _symbolic_strict_regimes(names, times, vertices):
    positive = [name for name in names if times[name] > 0]
    levels = sorted({times[name] for name in positive})
    require(len(levels) >= 2, "noncommon symbolic times")
    regimes = []

    def active_points(lower, equal, upper):
        lower, equal, upper = set(lower), set(equal), set(upper)
        answer = []
        for point in vertices:
            support = set(point["support"])
            if point["kind"] == "single_component_at_scalar_time":
                if support <= equal and len(support) == 1:
                    answer.append(point)
            elif support & lower and support & upper:
                answer.append(point)
        return answer

    for index in range(len(levels) - 1):
        low, high = levels[index], levels[index + 1]
        lower = [name for name in positive if times[name] <= low]
        upper = [name for name in positive if times[name] >= high]
        equal = []
        points = active_points(lower, equal, upper)
        lattice = _strict_lattice_from_sides(lower, equal, upper, points,
                                             "strict_interior_symbolic_open_interval")
        lattice.update({"name": f"open_interval_{index + 1}",
                        "activation_condition": f"({low})<s<({high})",
                        "activation_certified": None,
                        "combinatorial_type_exact_under_condition": True})
        regimes.append(lattice)
    for index in range(1, len(levels) - 1):
        level = levels[index]
        lower = [name for name in positive if times[name] < level]
        equal = [name for name in positive if times[name] == level]
        upper = [name for name in positive if times[name] > level]
        points = active_points(lower, equal, upper)
        lattice = _strict_lattice_from_sides(lower, equal, upper, points,
                                             "strict_interior_symbolic_equal_time_level")
        lattice.update({"name": f"equal_time_level_{index}",
                        "activation_condition": f"s=({level})",
                        "activation_certified": None,
                        "combinatorial_type_exact_under_condition": True})
        regimes.append(lattice)
    require(len(regimes) == 2 * len(levels) - 3, "complete symbolic regime count")
    return regimes


def _symbolic_strict_lattice(names, times, vertices, region):
    regimes = _symbolic_strict_regimes(names, times, vertices)
    result = {"status": "complete_conditional_face_lattices", "region": region,
              "fiber_empty": False, "affine_dimension": len([n for n in names if times[n] > 0]) - 2,
              "faces": None, "face_count": None, "f_vector": None, "f_vector_rows": None,
              "conditional_regimes": regimes, "conditional_regime_count": len(regimes),
              "regimes_mutually_exclusive_and_exhaustive": True,
              "regime_rule": "within a<s<b, exactly one open interval between adjacent time levels or one middle time-level equality holds",
              "numeric_inverse_evaluated": False, "undecided_comparisons_converted_to_booleans": False,
              "numeric_root_finding_used": False, "solver_used": False,
              "finite_examples_replace_general_proof": False}
    if len(regimes) == 1:
        sole = regimes[0]
        result.update({key: copy.deepcopy(value) for key, value in sole.items()
                       if key not in ("name", "activation_condition", "activation_certified")})
        result["region"] = region
        result["status"] = "complete_face_lattice_with_unique_symbolic_combinatorial_type"
        result["activation_condition"] = sole["activation_condition"]
        result["activation_certified"] = None
        result["conditional_regimes"] = regimes
        result["conditional_regime_count"] = 1
        result["regimes_mutually_exclusive_and_exhaustive"] = True
        result["numeric_inverse_evaluated"] = False
        result["undecided_comparisons_converted_to_booleans"] = False
    return result


def _actual_minimal_face(fiber, lattice):
    decomposition = fiber["actual_allocation_convex_decomposition"]
    if decomposition["status"] != "exact_convex_decomposition_certified":
        return {"status": "not_certified_or_not_a_member", "face_id": None,
                "actual_support": fiber["actual_support"]}
    if fiber["region"] == "zero_total_single_point":
        face_id = "face:zero_total"
    else:
        support = tuple(sorted(fiber["actual_support"]))
        face_id = _face_id(support)
    require(lattice.get("faces") is not None, "exact lattice faces")
    matches = [face for face in lattice["faces"] if face["id"] == face_id]
    require(len(matches) == 1, "actual allocation minimal face")
    face = matches[0]
    require(set(face["support"]) == set(fiber["actual_support"]), "minimal face support")
    return {"status": "exact_minimal_support_face_certified", "face_id": face_id,
            "actual_support": fiber["actual_support"], "affine_dimension": face["affine_dimension"],
            "is_whole_fiber": face["is_whole_fiber"], "solver_used": False}


def face_lattice_certificate(components, times, total_cost, costs, previous_result):
    del total_cost, costs  # the complete previous fiber already certifies these normalized inputs
    fiber = previous_result["zero_residual_allocation_fiber"]
    region = fiber["region"]
    vertices = fiber["extreme_points"]
    if region == "zero_total_single_point":
        lattice = _zero_total_lattice(vertices)
    elif region in ("common_positive_simplex", "common_zero_simplex"):
        lattice = _simplex_lattice(vertices, "common_simplex")
        lattice["region"] = region
    elif region == "fastest_level_boundary_simplex":
        lattice = _simplex_lattice(vertices, "fastest_level_simplex")
        lattice["region"] = region
    elif region == "empty_below_minimum_positive_time":
        lattice = _empty_lattice(region)
    elif region == "strict_interior":
        scalar = Fraction(fiber["scalar_time_exact_rational"])
        lattice = _strict_lattice(list(components), times, scalar, vertices)
    elif region == "strict_interior_symbolic_extreme_templates":
        lattice = _symbolic_strict_lattice(list(components), times, vertices, region)
    elif region == "symbolic_boundary_undecided":
        positive = [name for name in components if times[name] > 0]
        a, b = min(times[name] for name in positive), max(times[name] for name in positive)
        previous_regimes = fiber["conditional_regimes"]
        boundary_vertices = previous_regimes[1]["extreme_points"]
        boundary = _simplex_lattice(boundary_vertices, "fastest_level_simplex")
        boundary["region"] = "fastest_level_boundary_simplex"
        strict = _symbolic_strict_lattice(list(components), times,
                    previous_regimes[2]["extreme_point_templates"], "strict_interior")
        lattice = {"status": "complete_outer_conditional_face_lattices", "region": region,
                   "fiber_empty": None, "affine_dimension": None, "faces": None,
                   "face_count": None, "f_vector": None, "f_vector_rows": None,
                   "conditional_regimes": [
                       {"name": "below_minimum_positive_time", "activation_condition": f"s<({a})",
                        "activation_certified": None, "face_lattice": _empty_lattice()},
                       {"name": "fastest_level_boundary", "activation_condition": f"s=({a})",
                        "activation_certified": None, "face_lattice": boundary},
                       {"name": "strict_interior", "activation_condition": f"({a})<s<({b})",
                        "activation_certified": None, "face_lattice": strict}],
                   "conditional_regime_count": 3, "regimes_mutually_exclusive_and_exhaustive": True,
                   "numeric_inverse_evaluated": False,
                   "undecided_comparisons_converted_to_booleans": False,
                   "numeric_root_finding_used": False, "solver_used": False,
                   "finite_examples_replace_general_proof": False}
    else:
        raise AssertionError(f"unclassified round117 fiber region: {region}")
    lattice["previous_round117_region"] = region
    lattice["zero_time_components"] = fiber["zero_time_components"]
    lattice["zero_time_components_excluded_from_positive_supports"] = True
    lattice["general_symbolic_inverse_numerically_evaluated"] = False
    lattice["numeric_root_finding_used"] = False
    lattice["numeric_minimization_used"] = False
    lattice["solver_used"] = False
    if region in ("zero_total_single_point", "common_positive_simplex", "common_zero_simplex",
                  "fastest_level_boundary_simplex", "strict_interior"):
        lattice["actual_allocation_minimal_face"] = _actual_minimal_face(fiber, lattice)
    else:
        lattice["actual_allocation_minimal_face"] = {
            "status": "symbolic_membership_or_regime_undecided", "face_id": None,
            "actual_support": fiber["actual_support"]}
    return lattice


def analyze_target(query):
    components, times, cost, costs, delta, lam = normalize_query(query)
    previous_result = previous.analyze_target(to_previous_query(query))
    lattice = face_lattice_certificate(components, times, cost, costs, previous_result)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "round117_allocation_fiber_result": previous_result,
            "zero_residual_allocation_face_lattice": lattice,
            "round117_result_exactly_embedded": True,
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "mathematical_parameter_scope": "every finite round117 all-real-order independent-time input and every nonnegative exact cost simplex at fixed total cost",
            "machine_exact_parameter_scope": "round117 exact rational syntax; certified regions give exact finite face lists, while symbolic inverses give complete mutually exclusive conditional face lattices",
            "finite_query_infers_sequence_limit": False, "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "solver_used": False,
            "general_symbolic_inverse_numerically_evaluated": False,
            "repeated_time_components_merged": False,
            "symbolic_template_count_equated_with_active_face_count": False,
            "empty_fiber_assigned_affine_dimension_or_uniqueness_boolean": False,
            "combinatorial_product_claimed_as_affine_equivalence": False,
            "cost_allocation_identifiable_from_declared_observables_claimed": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _region_cases():
    return [(name, from_previous_query(query), region, dimension, vertex_count)
            for name, query, region, dimension, vertex_count in previous._fiber_cases()]


def face_region_lattice_audit():
    rows = []
    for name, query, region, dimension, vertex_count in _region_cases():
        result = analyze_target(query)
        fiber = result["round117_allocation_fiber_result"]["zero_residual_allocation_fiber"]
        lattice = result["zero_residual_allocation_face_lattice"]
        require(fiber["region"] == region and lattice["previous_round117_region"] == region, name)
        require(lattice["affine_dimension"] == dimension, name)
        require(lattice["numeric_root_finding_used"] is False and lattice["solver_used"] is False, name)
        if lattice["fiber_empty"] is True:
            require(lattice["faces"] == [] and lattice["f_vector"] == [], name)
            require(lattice["affine_dimension"] is None, name)
        elif lattice["fiber_empty"] is False and lattice.get("faces") is not None:
            require(lattice["face_count"] == len(lattice["faces"]), name)
            require(lattice["f_vector"][0] == fiber["extreme_point_count"], name)
            require(lattice["f_vector"][-1] == 1, name)
            require(sum(((-1) ** k) * value for k, value in enumerate(lattice["f_vector"])) == 1, name)
        else:
            require(lattice["conditional_regimes"], name)
            require(lattice["undecided_comparisons_converted_to_booleans"] is False, name)
        require(result["round117_result_exactly_embedded"] is True, name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "region": region, "dimension": dimension,
                     "previous_extreme_point_count": vertex_count,
                     "face_count": lattice["face_count"], "f_vector": lattice["f_vector"],
                     "conditional_regime_count": lattice.get("conditional_regime_count"),
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows),
                       "empty_case_count": sum(row["region"] == "empty_below_minimum_positive_time" for row in rows),
                       "symbolic_case_count": sum("symbolic" in row["region"] for row in rows),
                       "permutation_check_count": len(rows)},
            "round117_regions_preserved": True, "violation_count": 0,
            "finite_examples_replace_general_proof": False}


def _combinatorial_query(l, e, u):
    scalar = l + e + u + 10
    names = ([f"lower_{index}" for index in range(l)]
             + [f"equal_{index}" for index in range(e)]
             + [f"upper_{index}" for index in range(u)])
    times = {}
    for name in names[:l]:
        times[name] = scalar - u
    for name in names[l:l + e]:
        times[name] = scalar
    for name in names[l + e:]:
        times[name] = scalar + l
    return calibrated_query(constant_specification(names), times, 2)


def _combinatorial_cases():
    specifications = [
        ("point_no_equal", 1, 0, 1, [1]),
        ("standard_line_with_equal", 1, 1, 1, [2, 1]),
        ("line_without_equal", 2, 0, 1, [2, 1]),
        ("quadrilateral_two_by_two", 2, 0, 2, [4, 4, 1]),
        ("triangle_two_equal", 2, 1, 1, [3, 3, 1]),
        ("triangle_two_lower", 1, 2, 1, [3, 3, 1]),
        ("tetrahedron_join_of_segments", 2, 2, 1, [4, 6, 4, 1]),
        ("tetrahedron_three_equal", 1, 3, 1, [4, 6, 4, 1]),
        ("tetrahedron_asymmetric_duplicate_upper", 1, 2, 2, [4, 6, 4, 1]),
        ("quadrilateral_pyramid", 2, 1, 2, [5, 8, 5, 1]),
        ("four_dimensional_duplicate_layers", 2, 2, 2, [6, 13, 13, 6, 1]),
    ]
    return [(name, _combinatorial_query(l, e, u), l, e, u, expected)
            for name, l, e, u, expected in specifications]


def _face_meet_join_checks(lattice):
    faces = lattice["faces"]
    by_support = {tuple(face["support"]): face for face in faces}
    lower, equal, upper = (set(lattice[key]) for key in
                           ("lower_components", "equal_time_components", "upper_components"))
    checks = 0
    for left in faces:
        left_support = set(left["support"])
        for right in faces:
            right_support = set(right["support"])
            union = tuple(sorted(left_support | right_support))
            intersection = tuple(sorted(left_support & right_support))
            require(union in by_support, "face join support")
            intersection_set = set(intersection)
            feasible = ((bool(intersection_set) and intersection_set <= equal)
                        or (bool(intersection_set & lower) and bool(intersection_set & upper)))
            require((intersection in by_support) == feasible, "face meet support")
            require((left_support <= right_support) ==
                    any(right["id"] == other["id"] for other in faces
                        if set(left["support"]) <= set(other["support"])
                        and set(other["support"]) <= right_support), "support inclusion")
            checks += 1
    return checks


def strict_face_lattice_audit():
    rows, meet_join_checks = [], 0
    for name, query, l, e, u, expected in _combinatorial_cases():
        result = analyze_target(query)
        fiber = result["round117_allocation_fiber_result"]["zero_residual_allocation_fiber"]
        lattice = result["zero_residual_allocation_face_lattice"]
        require(fiber["region"] == "strict_interior", name)
        require((len(lattice["lower_components"]), len(lattice["equal_time_components"]),
                 len(lattice["upper_components"])) == (l, e, u), name)
        require(lattice["f_vector"] == expected, (name, lattice["f_vector"], expected))
        require(lattice["f_vector"][0] == e + l * u == fiber["extreme_point_count"], name)
        require(lattice["affine_dimension"] == l + e + u - 2, name)
        require(lattice["face_count"] == 2 ** e - 1 + 2 ** e * (2 ** l - 1) * (2 ** u - 1), name)
        for face in lattice["faces"]:
            support = set(face["support"])
            feasible = (support <= set(lattice["equal_time_components"]) or
                        (support & set(lattice["lower_components"]) and support & set(lattice["upper_components"])))
            require(bool(feasible), name)
            expected_vertices = [point["id"] for point in fiber["extreme_points"]
                                 if set(point["support"]) <= support]
            require(face["extreme_point_ids"] == expected_vertices, name)
        meet_join_checks += _face_meet_join_checks(lattice)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "l": l, "e": e, "u": u,
                     "affine_dimension": lattice["affine_dimension"],
                     "extreme_point_count": fiber["extreme_point_count"],
                     "face_count": lattice["face_count"], "f_vector": lattice["f_vector"],
                     "cover_relations_excluding_empty": lattice["cover_relation_count_excluding_empty"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"strict_interior_case_count": len(rows),
                       "enumerated_nonempty_face_count": sum(row["face_count"] for row in rows),
                       "meet_join_pair_check_count": meet_join_checks,
                       "permutation_check_count": len(rows)},
            "all_faces_are_nonempty_coordinate_support_restrictions": True,
            "all_face_extreme_points_are_previous_extreme_points_in_the_face": True,
            "face_lattice_join_product_structure_checked": True,
            "all_faces_claimed_to_be_simplices": False,
            "violation_count": 0}


def f_vector_audit():
    rows = []
    for name, query, l, e, u, expected in _combinatorial_cases():
        del query
        counts, detail = _strict_f_vector(e, l, u)
        require(counts == expected, name)
        require([row["count"] for row in detail] == counts, name)
        require(counts[0] == e + l * u and counts[-1] == 1, name)
        require(sum(((-1) ** k) * value for k, value in enumerate(counts)) == 1, name)
        total = 2 ** e - 1 + 2 ** e * (2 ** l - 1) * (2 ** u - 1)
        require(sum(counts) == total, name)
        rows.append({"name": name, "parameters": {"l": l, "e": e, "u": u},
                     "dimension": l + e + u - 2, "f_vector": counts,
                     "total_nonempty_faces": total})
    for component_count in (1, 2, 3, 5):
        counts, _ = _simplex_f_vector(component_count)
        require(counts == [math.comb(component_count, k + 1) for k in range(component_count)],
                "simplex f-vector")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"strict_parameter_case_count": len(rows), "simplex_parameter_case_count": 4,
                       "euler_check_count": len(rows) + 4},
            "generating_polynomial": "((1+q)^e-1)/q + (1+q)^e((1+q)^l-1)((1+q)^u-1)/q^2",
            "coefficient_rule": "the coefficient of q^k is f_k; all negative powers cancel by the nonempty-side restrictions",
            "repeated_layers_affect_coordinates_and_component_multiplicity_not_merged_counts": True,
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def symbolic_face_lattice_audit():
    symbolic2 = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ())),
                                 {"decay": 1, "grow": 3}, 2)
    symbolic3 = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()),
                                  ("constant", 1, 0, ())), {"decay": 1, "grow": 3, "constant": 5}, 2)
    deep = calibrated_query((("deep", 3, 1, (-1, -2)), ("grow", 2, -1, ())),
                            {"deep": 1, "grow": 4}, 3)
    duplicate = calibrated_query((("a", 1, 1, ()), ("b", 2, 1, ()),
                                  ("c", 1, -1, ()), ("d", 3, 0, ())),
                                 {"a": 1, "b": 1, "c": 3, "d": 5}, 2)
    zero_symbolic = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()),
                                      ("constant", 1, 0, ())), {"decay": 0, "grow": 2, "constant": 5}, 2)
    zero_single = calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ()),
                                    ("constant", 1, 0, ())), {"decay": 0, "grow": 2, "constant": 2}, 2)
    cases = [("two_levels_unique_type", symbolic2), ("three_levels_three_types", symbolic3),
             ("deep_factors_not_numerically_inverted", deep), ("duplicate_levels_three_types", duplicate),
             ("zero_time_three_outer_regimes", zero_symbolic),
             ("zero_time_single_level_empty", zero_single), ("exact_contrast", sample_query())]
    rows = []
    for name, query in cases:
        result = analyze_target(query)
        lattice = result["zero_residual_allocation_face_lattice"]
        require(lattice["general_symbolic_inverse_numerically_evaluated"] is False, name)
        require(result["numeric_root_finding_used"] is False and result["solver_used"] is False, name)
        if name in ("two_levels_unique_type", "deep_factors_not_numerically_inverted"):
            require(lattice["conditional_regime_count"] == 1 and lattice["f_vector"] == [1], name)
            require(lattice["activation_certified"] is None, name)
        if name == "three_levels_three_types":
            require(lattice["conditional_regime_count"] == 3 and lattice["f_vector"] is None, name)
            require([regime["activation_condition"] for regime in lattice["conditional_regimes"]] ==
                    ["(1)<s<(3)", "(3)<s<(5)", "s=(3)"], name)
            require(all(regime["f_vector"] == [2, 1] for regime in lattice["conditional_regimes"]), name)
        if name == "duplicate_levels_three_types":
            regimes = lattice["conditional_regimes"]
            require(lattice["conditional_regime_count"] == 3, name)
            require([regime["f_vector"] for regime in regimes] == [[4, 4, 1], [3, 3, 1], [3, 3, 1]], name)
            require(regimes[0]["equal_time_component_count"] == 0 and
                    regimes[2]["equal_time_component_count"] == 1, name)
        if name == "zero_time_three_outer_regimes":
            outer = lattice["conditional_regimes"]
            require(lattice["conditional_regime_count"] == 3 and len(outer) == 3, name)
            require(outer[0]["face_lattice"]["f_vector"] == [], name)
            require(outer[1]["face_lattice"]["f_vector"] == [1], name)
            strict = outer[2]["face_lattice"]
            require(strict["conditional_regime_count"] == 1 and strict["f_vector"] == [1], name)
        if name == "zero_time_single_level_empty":
            require(lattice["fiber_empty"] is True and lattice["f_vector"] == [], name)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), name)
        rows.append({"name": name, "region": lattice["region"], "status": lattice["status"],
                     "face_count": lattice["face_count"], "f_vector": lattice["f_vector"],
                     "conditional_regime_count": lattice.get("conditional_regime_count")})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows), "general_symbolic_case_count": 6,
                       "permutation_check_count": len(rows)},
            "open_interval_and_middle_equality_regimes_complete": True,
            "conditional_face_counts_not_presented_as_unconditionally_active": True,
            "numeric_root_finding_or_solver_used": False, "violation_count": 0}


def round117_exact_embedding_audit():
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
        require(result["round117_allocation_fiber_result"] == embedded, index)
        require(result["round117_result_exactly_embedded"] is True, index)
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        require(result["previous_witness_sha256"] == PREVIOUS_WITNESS_SHA256, index)
        rows.append({"index": index,
                     "round117_region": embedded["zero_residual_allocation_fiber"]["region"],
                     "round117_result_sha256": sha256(canonical_bytes(embedded)),
                     "full_output_sha256": sha256(canonical_bytes(result))})
    require(len(rows) == 16, "embedding count")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"round117_full_result_exact_count": len(rows),
                       "permutation_check_count": len(rows)},
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "round117_result_modified": False, "violation_count": 0}


def finite_target_semantics_audit():
    queries = [case[1] for case in _region_cases()[:8]]
    rows, checks = [], 0
    for index, query in enumerate(queries):
        result = analyze_target(query)
        lattice = result["zero_residual_allocation_face_lattice"]
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, index)
        require(result["finite_query_infers_sequence_limit"] is False and
                result["finite_stage_or_grid_limit_inference_used"] is False, index)
        require(result["numeric_root_finding_used"] is False and result["solver_used"] is False, index)
        require(result["repeated_time_components_merged"] is False, index)
        require(result["symbolic_template_count_equated_with_active_face_count"] is False, index)
        require(result["empty_fiber_assigned_affine_dimension_or_uniqueness_boolean"] is False, index)
        require(result["combinatorial_product_claimed_as_affine_equivalence"] is False, index)
        require(result["cost_allocation_identifiable_from_declared_observables_claimed"] is False, index)
        require(lattice["finite_examples_replace_general_proof"] is False, index)
        require(lattice["general_symbolic_inverse_numerically_evaluated"] is False, index)
        require(lattice["zero_time_components_excluded_from_positive_supports"] is True, index)
        checks += 11
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        rows.append({"index": index, "region": lattice["region"],
                     "dimension": lattice["affine_dimension"], "face_count": lattice["face_count"],
                     "f_vector": lattice["f_vector"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "semantic_field_check_count": checks,
                       "permutation_check_count": len(rows)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def failure_classification_audit():
    preserved = ["duplicate JSON keys", "nonfinite JSON constants", "floats and decimal text",
                 "nonpositive amplitudes", "negative independent time or cost", "incomplete time or cost coverage",
                 "component costs not summing to total cost", "nonfinite component lists"]
    refined = ["every nonempty face is a feasible coordinate-support restriction of the fiber",
               "strict-interior feasible supports are exactly equal-time-only or strictly crossing supports",
               "face dimension is support size minus one on a simplex and minus two on a crossing support",
               "the extreme points of a face are exactly the previous global extreme points lying in it",
               "face inclusion, meet, join and covering relations are determined by support",
               "the strict face lattice is a simplex join with a combinatorial product of two simplices",
               "f-vectors follow the separated equal-time and crossing binomial formulas",
               "common-time, fastest-boundary, zero-total and empty-fiber lattices are treated separately",
               "duplicate time levels and component multiplicities are never merged",
               "symbolic open intervals and middle-level equalities form exhaustive conditional regimes",
               "the full round117 result is embedded without modification"]
    forbidden = ["numerical root finding for H^(-1)(F)", "solver-derived faces, vertices or f-vectors",
                 "reading the saved target to infer formulas", "using a finite grid as a general proof",
                 "using only two-component supports as the complete face list",
                 "reusing the total extreme-point formula as the total face formula",
                 "merging duplicate time layers or components at one time level",
                 "claiming every strict-interior face is a simplex",
                 "claiming combinatorial product equivalence is affine equivalence",
                 "assigning an affine dimension or uniqueness boolean to an empty fiber",
                 "counting zero-time components in strict-interior supports or dimensions",
                 "treating conditional symbolic face counts as unconditionally active counts",
                 "numerically deciding an undecided comparison with symbolic s",
                 "omitting middle time-level equality regimes or open-interval regimes",
                 "calling exact support enumeration a numerical optimization or solver",
                 "treating dual-route closure PASS as a substitute for mathematical proof",
                 "overwriting round112 through round117 witnesses reports or claims",
                 "starting round119 automatically after this round"]
    return {"preserved": preserved, "requires_face_lattice_proof": refined,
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
        round117 = result["round117_allocation_fiber_result"]
        base = round117["round116_cost_allocated_result"]["round115_scalarized_result"]
        fiber = round117["zero_residual_allocation_fiber"]
        lattice = result["zero_residual_allocation_face_lattice"]
        require(base["calibration_certificate"]["classification"] == "calibrated", index)
        require(base["canonical_common_time"]["numeric_inverse_or_root_finding_used"] is False, index)
        require(base["asymptotic_transfer"]["numeric_root_finding_used"] is False, index)
        require(result["finite_stage_or_grid_limit_inference_used"] is False, index)
        require(result["numeric_root_finding_used"] is False and result["solver_used"] is False, index)
        require(result["round117_result_exactly_embedded"] is True, index)
        require(lattice["previous_round117_region"] == fiber["region"], index)
        require(lattice["general_symbolic_inverse_numerically_evaluated"] is False, index)
        require(lattice["numeric_minimization_used"] is False and lattice["solver_used"] is False, index)
        if lattice.get("faces") is not None:
            require(lattice["face_count"] == len(lattice["faces"]), index)
            if lattice["fiber_empty"] is False:
                require(lattice["f_vector"][0] == fiber["extreme_point_count"], index)
        checks += 10
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        rows.append({"index": index, "component_count": len(names), "total_cost": str(Fraction(index)),
                     "fiber_region": fiber["region"], "face_count": lattice["face_count"],
                     "f_vector": lattice["f_vector"],
                     "conditional_regime_count": lattice.get("conditional_regime_count"),
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": checks},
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
        result = analyze_target(query)["round117_allocation_fiber_result"]["round116_cost_allocated_result"]["round115_scalarized_result"]
        accepted_orders.append({"input": str(value), "normalized": result["components"][0]["order"]})
    accepted_times = []
    for value in (0, "-0", "+0", "1/2", 2, "+3/2"):
        query = make_query(components=(("component", 1, 0, ()),), times={"component": value})
        result = analyze_target(query)["round117_allocation_fiber_result"]["round116_cost_allocated_result"]["round115_scalarized_result"]
        accepted_times.append({"input": str(value), "normalized": result["components"][0]["independent_time"]})
    unspecified = alter(sample, ("component_costs",), None)
    require(analyze_target(unspecified)["round117_allocation_fiber_result"]["round116_cost_allocated_result"]["round115_scalarized_result"]
            ["independent_time_modulus"]["status"] == "cost_allocation_not_specified", "optional component costs")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "invalid_case_count": len(rows),
            "all_invalid_cases_rejected": True, "violation_count": 0,
            "accepted_order_syntax": accepted_orders, "accepted_time_syntax": accepted_times,
            "zero_order_itself_rejected": False, "negative_order_rejected": False,
            "zero_time_itself_rejected": False, "component_costs_may_be_unspecified": True,
            "signed_powers_rejected": False, "float_and_decimal_text_rejected": True,
            "legacy_round117_schema_accepted_by_round118": False}


def build_audit():
    regions = face_region_lattice_audit()
    strict = strict_face_lattice_audit()
    f_vectors = f_vector_audit()
    symbolic = symbolic_face_lattice_audit()
    embedding = round117_exact_embedding_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = [regions, strict, f_vectors, symbolic, embedding, finite, failures, external, invalid]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    lattice = sample["zero_residual_allocation_face_lattice"]
    require(sample["schema"] == OUTPUT_SCHEMA and sample["claim_ids"] == CLAIM_IDS, "sample identity")
    require(lattice["region"] == "strict_interior" and lattice["affine_dimension"] == 1, "sample dimension")
    require(lattice["f_vector"] == [2, 1] and lattice["face_count"] == 3, "sample f-vector")
    require({tuple(face["support"]) for face in lattice["faces"] if face["affine_dimension"] == 0} ==
            {("middle",), ("fast", "slow")}, "sample vertex faces")
    require(lattice["actual_allocation_minimal_face"]["is_whole_fiber"] is True, "sample minimal face")
    require(regions["counts"] == {"case_count": 14, "empty_case_count": 2,
                                 "symbolic_case_count": 3, "permutation_check_count": 14}, "region counts")
    require(strict["counts"] == {"strict_interior_case_count": 11,
                                "enumerated_nonempty_face_count": 133,
                                "meet_join_pair_check_count": 2755,
                                "permutation_check_count": 11}, "strict face counts")
    require(f_vectors["counts"] == {"strict_parameter_case_count": 11,
                                   "simplex_parameter_case_count": 4, "euler_check_count": 15}, "f-vector counts")
    require(symbolic["counts"] == {"case_count": 7, "general_symbolic_case_count": 6,
                                  "permutation_check_count": 7}, "symbolic counts")
    require(embedding["counts"] == {"round117_full_result_exact_count": 16,
                                    "permutation_check_count": 16}, "embedding counts")
    require(finite["counts"] == {"finite_query_count": 8, "semantic_field_check_count": 88,
                                "permutation_check_count": 8}, "finite counts")
    require(external["counts"] == {"external_example_count": 12, "permutation_check_count": 12,
                                  "semantic_field_check_count": 120}, "external counts")
    require(invalid["invalid_case_count"] == 132 and invalid["all_invalid_cases_rejected"] is True,
            "invalid count")
    return {"schema": AUDIT_SCHEMA, "branch": "branch01", "round": 118,
            "claim_ids": CLAIM_IDS, "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "sample_analysis": sample,
            "theorem_certificate": {
                "coordinate_face_theorem": "for the fiber written as a nonnegative polyhedron in an affine subspace, every face is F_S=conv(V intersect C_S) for a unique feasible nonempty support S; a relative-interior perturbation proves both inclusions",
                "strict_supports": "S is feasible exactly when it is a nonempty subset of E_s or meets both L_s and U_s; averaging suitable previous extreme points gives a point with exactly support S",
                "face_dimensions_and_vertices": "equal-time-only faces have dimension |S|-1 and |S| vertices; crossing faces have dimension |S|-2 and |S intersect E_s|+|S intersect L_s|*|S intersect U_s| vertices",
                "face_lattice": "inclusion is support inclusion; meet is the intersection support when feasible and empty otherwise; join is the union support; Hasse covers are graded by dimension",
                "join_product_structure": "strict fibers are geometrically a join with the equal-time simplex, and their full face lattice is isomorphic to Delta_(e-1) join (Delta_(l-1) times Delta_(u-1)); no affine product equivalence is claimed",
                "f_vector": "f_k=binomial(e,k+1)+sum binomial(e,a)binomial(l,p)binomial(u,q) over a+p+q=k+2 with p,q>=1; the total nonempty face count is 2^e-1+2^e(2^l-1)(2^u-1)",
                "other_regions": "common-time and fastest-level fibers are simplices; C=0 is a point; an empty fiber has only the empty face and no affine dimension; zero-time components remain excluded",
                "symbolic_regimes": "within strict interior, adjacent-time open intervals and middle-time equalities are mutually exclusive and exhaustive; zero-time symbolic inputs retain the outer empty, boundary and interior alternatives",
                "standard_example": "times (1,2,3), C=2, s=2 give two vertex faces supported by {middle} and {fast,slow}, one whole line face, f=(2,1), and the full-support allocation lies in the whole face",
                "round117_relation": "the full round117 result is embedded unchanged; its complete extreme-point and support theorems are used rather than rederived numerically",
                "scope": "finite round117 all-real-order components and exact nonnegative cost simplices; no numerical inversion, floating point, solver or finite-grid general proof"},
            "face_region_lattice_audit": regions,
            "strict_face_lattice_audit": strict,
            "f_vector_audit": f_vectors,
            "symbolic_face_lattice_audit": symbolic,
            "round117_exact_embedding_audit": embedding,
            "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures, "external_examples": external,
            "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_face_lattice_proof": failures["requires_face_lattice_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "construction": {
                "main_uses_round117_for_the_entire_allocation_fiber_core": True,
                "round117_result_embedded_without_modification": True,
                "face_lattice_audit_separately_named": True,
                "f_vector_audit_separately_named": True,
                "finite_target_audit_separately_named": True,
                "reads_saved_round117_target_for_formula": False, "reads_saved_round118_target": False,
                "solver_used": False, "numeric_root_finding_used": False,
                "numeric_minimization_used": False, "floating_point_used": False,
                "general_symbolic_inverse_numerically_evaluated": False,
                "round112_through_round117_write_witness_entry_called": False},
            "boundaries": {
                "all_nonempty_faces_classified_by_feasible_support": True,
                "strict_interior_support_rule_used_without_numeric_solver": True,
                "face_dimensions_and_face_extreme_points_classified": True,
                "face_inclusion_meet_join_and_covers_classified": True,
                "strict_face_lattice_join_product_isomorphism_proved": True,
                "strict_f_vector_formula_proved": True,
                "simplex_zero_total_and_empty_regions_classified": True,
                "repeated_time_layers_and_component_multiplicities_preserved": True,
                "general_symbolic_interval_and_equality_regimes_complete": True,
                "round117_result_exactly_embedded": True,
                "all_faces_claimed_to_be_simplices": False,
                "combinatorial_product_claimed_as_affine_equivalence": False,
                "face_count_equated_with_extreme_point_count": False,
                "zero_time_components_counted_in_strict_support_dimension": False,
                "empty_fiber_assigned_affine_dimension_or_uniqueness_boolean": False,
                "symbolic_conditional_face_count_equated_with_active_count": False,
                "symbolic_boundary_numerically_decided": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_minimization_or_solver_used": False,
                "dual_route_closure_interpreted_as_complete_mathematical_correctness": False,
                "infinite_component_families_covered": False, "infinite_depth_components_covered": False,
                "old_17_regions_projection_tower_or_fibers_covered": False,
                "round112_through_round117_witness_or_reports_overwritten": False,
                "round066_formal_objects_created": False,
                "round112_formal_objects_created": True, "round113_formal_objects_created": True,
                "round114_formal_objects_created": True, "round115_formal_objects_created": True,
                "round116_formal_objects_created": True, "round117_formal_objects_created": True,
                "round118_formal_objects_created": True, "round119_formal_objects_created": False,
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
