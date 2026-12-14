"""Branch 01 round 059: compact cluster sets and failure of the converse.

The compact-net result and the four-uniform two-arm counterexample are proved in
this round's theorem document. Finite two-arm targets are separately named
audits. The infinite model uses proof-derived crossings, phases, geometric tails
and a strict termwise dominance certificate; no infinite set is enumerated.
No saved target, solver, witness fitting, or coefficient search is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_actual_slope_intercept as secondary
from . import branch01_compact_optimal_transversal as compact

require = compact.require
VerificationError = compact.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-secondary-cluster-sharpness.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "af0ac8586e757bf327e0da7cd41c317de8f4cda8e624bf5cfcb2e27980173701"
)
ARMS = ("A", "B")


def canonical_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def finite_two_arm_audit() -> dict:
    """Finite targets audit pairwise-union branches and the finite converse."""
    counts = {
        "arm_pair_count": 0,
        "arm_hypergraph_total": 0,
        "cross_edge_total": 0,
        "product_transversal_total": 0,
        "branch_law_check_count": 0,
        "cost_additivity_check_count": 0,
        "value_min_check_count": 0,
        "finite_secondary_minimizer_total": 0,
        "finite_late_secondary_activation_check_count": 0,
        "violation_count": 0,
    }
    for size_a in (1, 2):
        subsets_a = compact.bitmask_subsets(size_a)
        for size_b in (1, 2):
            subsets_b = compact.bitmask_subsets(size_b)
            total_size = size_a + size_b
            product_subsets = compact.bitmask_subsets(total_size)
            for edges_a in compact.bitmask_hypergraphs(size_a):
                transversals_a = tuple(s for s in subsets_a
                                       if compact.hits_all(s, edges_a))
                for edges_b in compact.bitmask_hypergraphs(size_b):
                    transversals_b = tuple(s for s in subsets_b
                                           if compact.hits_all(s, edges_b))
                    counts["arm_pair_count"] += 1
                    counts["arm_hypergraph_total"] += 2
                    cross_edges = tuple(
                        tuple(edge_a) + tuple(size_a + vertex for vertex in edge_b)
                        for edge_a in edges_a for edge_b in edges_b
                    )
                    counts["cross_edge_total"] += len(cross_edges)
                    product_transversals = tuple(
                        s for s in product_subsets
                        if compact.hits_all(s, cross_edges)
                    )
                    expected = tuple(
                        s for s in product_subsets
                        if tuple(v for v in s if v < size_a) in transversals_a
                        or tuple(v - size_a for v in s if v >= size_a)
                        in transversals_b
                    )
                    require(set(product_transversals) == set(expected),
                            (size_a, size_b, edges_a, edges_b,
                             "pairwise-union branch law"))
                    counts["branch_law_check_count"] += 1
                    counts["product_transversal_total"] += len(product_transversals)

                    base_weights = tuple(Fraction(1 + i % 3)
                                         for i in range(total_size))
                    direction_weights = tuple(Fraction((i + 1) % 2)
                                              for i in range(total_size))
                    rows_a = secondary.cost_rows(
                        transversals_a, base_weights[:size_a],
                        direction_weights[:size_a])
                    rows_b = secondary.cost_rows(
                        transversals_b, base_weights[size_a:],
                        direction_weights[size_a:])
                    product_rows = secondary.cost_rows(
                        product_transversals, base_weights, direction_weights)
                    cost_a = {s: (w, v) for s, w, v in secondary.cost_rows(
                        subsets_a, base_weights[:size_a], direction_weights[:size_a])}
                    cost_b = {s: (w, v) for s, w, v in secondary.cost_rows(
                        subsets_b, base_weights[size_a:], direction_weights[size_a:])}
                    for selected, base, direction in product_rows:
                        left = tuple(v for v in selected if v < size_a)
                        right = tuple(v - size_a for v in selected if v >= size_a)
                        require(base == cost_a[left][0] + cost_b[right][0]
                                and direction == (cost_a[left][1]
                                                  + cost_b[right][1]),
                                (selected, "two-arm cost additivity"))
                        counts["cost_additivity_check_count"] += 1
                    for time in map(Fraction, (0, "1/2", 2)):
                        product_value = secondary.ray_value(product_rows, time)
                        arm_value = min(secondary.ray_value(rows_a, time),
                                        secondary.ray_value(rows_b, time))
                        require(product_value == arm_value,
                                (size_a, size_b, time, "minimum of arm values"))
                        counts["value_min_check_count"] += 1

                    (_, _, eta, gamma,
                     horizon) = secondary.actual_parameters(product_rows)
                    secondary_rows = [row for row in product_rows
                                      if row[1] == gamma and row[2] == eta]
                    late_time = horizon + 1
                    late_value = secondary.ray_value(product_rows, late_time)
                    for _, base, direction in secondary_rows:
                        require(secondary.line_cost(base, direction, late_time)
                                == late_value,
                                "finite late secondary minimizer is optimal")
                        counts["finite_late_secondary_activation_check_count"] += 1
                    counts["finite_secondary_minimizer_total"] += len(secondary_rows)
    counts.update({
        "arm_universe_sizes": [1, 2],
        "arm_pair_count_expected": 100,
        "finite_ground_sets_make_the_converse_hold_at_a_late_time": True,
        "finite_activation_exported_to_infinite_models": False,
        "finite_enumeration_replaces_general_proof": False,
    })
    require(counts["arm_pair_count"] == 100, counts["arm_pair_count"])
    return counts


def require_arm(arm: str) -> None:
    require(arm in ARMS, arm)


def right_base(index: int) -> Fraction:
    require(type(index) is int and index >= 0, index)
    return Fraction(1, 1 << (index + 1))


def left_base(arm: str, index: int) -> Fraction:
    require_arm(arm)
    require(type(index) is int and index >= 0, index)
    shift = 2 if arm == "A" else 3
    return Fraction(1, 1 << (index + shift))


def left_direction(arm: str, index: int) -> Fraction:
    require_arm(arm)
    require(type(index) is int and index >= 0, index)
    denominator = 1 << (2 * index + 2)
    if arm == "B":
        denominator *= 2
    return Fraction(1, denominator)


def crossing_time(arm: str, index: int) -> Fraction:
    require_arm(arm)
    require(type(index) is int and index >= 0, index)
    scale = 1 if arm == "A" else 3
    return Fraction(scale * (1 << index))


def pair_term(arm: str, index: int, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(time >= 0, time)
    left = left_base(arm, index) + time * left_direction(arm, index)
    right = right_base(index)
    require(time != crossing_time(arm, index) or left == right,
            (arm, index, time, "crossing-time equality"))
    return min(left, right)


def phase_index(arm: str, time: Fraction) -> int:
    """A uses initial crossing 1; B uses initial crossing 3."""
    require_arm(arm)
    time = Fraction(time)
    require(time >= 0, time)
    phase = 0
    upper = Fraction(1 if arm == "A" else 3)
    while time >= upper:
        phase += 1
        upper *= 2
    return phase


def closed_pair_defect(arm: str, time: Fraction) -> Fraction:
    require_arm(arm)
    time = Fraction(time)
    phase = phase_index(arm, time)
    if arm == "A":
        return (Fraction(1) - Fraction(1, 1 << (phase + 1))
                + time * Fraction(1, 3 * (1 << (2 * phase))))
    return (Fraction(1) - Fraction(3, 1 << (phase + 2))
            + time * Fraction(1, 6 * (1 << (2 * phase))))


def prefix_pair_value(arm: str, horizon: int, time: Fraction) -> Fraction:
    require_arm(arm)
    require(type(horizon) is int and horizon >= 0, horizon)
    return sum((pair_term(arm, index, time) for index in range(horizon)),
               Fraction(0))


def prefix_pair_direct(arm: str, horizon: int, time: Fraction) -> Fraction:
    """Independent finite left/right product audit of an arm prefix."""
    require_arm(arm)
    time = Fraction(time)
    require(type(horizon) is int and horizon >= 0 and time >= 0,
            (arm, horizon, time))
    choices = []
    for mask in range(1 << horizon):
        total = Fraction(0)
        for index in range(horizon):
            total += (left_base(arm, index)
                      + time * left_direction(arm, index)
                      if mask & (1 << index) else right_base(index))
        choices.append(total)
    return min(choices)


def left_tail_base(arm: str, cutoff: int) -> Fraction:
    require_arm(arm)
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    shift = 1 if arm == "A" else 2
    return Fraction(1, 1 << (cutoff + shift))


def left_tail_direction(arm: str, cutoff: int) -> Fraction:
    require_arm(arm)
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    scale = 3 if arm == "A" else 6
    return Fraction(1, scale * (1 << (2 * cutoff)))


def closed_form_certificate(arm: str, time: Fraction) -> dict:
    time = Fraction(time)
    phase = phase_index(arm, time)
    value = closed_pair_defect(arm, time)
    cutoffs = (phase, phase + 1, phase + 4)
    for cutoff in cutoffs:
        reconstructed = (prefix_pair_value(arm, cutoff, time)
                         + left_tail_base(arm, cutoff)
                         + time * left_tail_direction(arm, cutoff))
        require(reconstructed == value,
                (arm, time, cutoff, "geometric-tail reconstruction"))
    residual = 1 - value
    require(residual > 0, (arm, time, "the arm asymptote is not active"))
    if phase >= 1:
        if arm == "A":
            lower = Fraction(1, 3 * (1 << (phase + 1)))
            upper = Fraction(1, 3 * (1 << phase))
        else:
            lower = Fraction(1, 1 << (phase + 2))
            upper = Fraction(1, 1 << (phase + 1))
        require(lower < residual <= upper,
                (arm, time, phase, residual, lower, upper))
    else:
        lower = upper = None
    return {
        "arm": arm, "time": str(time), "phase": phase,
        "pair_defect_value": str(value),
        "distance_to_limit": str(residual),
        "distance_strictly_positive": True,
        "residual_band_checked": phase >= 1,
        "residual_lower_bound": None if lower is None else str(lower),
        "residual_upper_bound": None if upper is None else str(upper),
        "geometric_tail_cutoffs": list(cutoffs),
        "infinite_set_enumerated": False,
    }


def canonical_pair_choice(arm: str, index: int, time: Fraction) -> str:
    """One valid optimizer: right below the phase boundary, left in its tail."""
    return "right" if index < phase_index(arm, time) else "left"


def strict_dominance_certificate(time: Fraction) -> dict:
    """A positive one-coordinate lower bound for E_A-E_B at every finite t."""
    time = Fraction(time)
    require(time >= 0, time)
    index = phase_index("B", time)
    require(time < crossing_time("B", index),
            (time, index, "B tail witness is on its left branch"))
    term_a = pair_term("A", index, time)
    term_b = pair_term("B", index, time)
    lower = term_a - term_b
    require(lower > 0, (time, index, term_a, term_b,
                        "strict one-coordinate gap"))
    termwise_checks = 0
    for other in range(index + 6):
        require(pair_term("B", other, time) <= pair_term("A", other, time),
                (time, other, "min(r,L/2) <= min(r,L)"))
        termwise_checks += 1
    value_a = closed_pair_defect("A", time)
    value_b = closed_pair_defect("B", time)
    exact_gap = value_a - value_b
    require(0 < lower <= exact_gap,
            (time, index, lower, exact_gap, "series gap dominates one term"))
    return {
        "time": str(time), "strict_witness_index": index,
        "witness_crossing_time": str(crossing_time("B", index)),
        "arm_A_term": str(term_a), "arm_B_term": str(term_b),
        "one_term_gap_lower_bound": str(lower),
        "arm_A_pair_defect": str(value_a), "arm_B_pair_defect": str(value_b),
        "exact_pair_defect_gap": str(exact_gap),
        "arm_B_strictly_below_arm_A": True,
        "termwise_order_check_count": termwise_checks,
        "termwise_order_rule": "min(r,L/2)<=min(r,L)",
        "strict_witness_rule": "n=N_B(t), hence t<3*2^n and min(r,L)>L/2",
        "infinite_set_enumerated": False,
    }


def model_parameter_certificate(base: Fraction, gap: Fraction) -> dict:
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0, (base, gap))
    for time in map(Fraction, (0, 1, 2, 7)):
        value_a = closed_pair_defect("A", time)
        value_b = closed_pair_defect("B", time)
        ray_value = base + gap * time + value_b
        secondary_defect = ray_value - gap * time
        require(value_b < value_a
                and secondary_defect == base + value_b
                and base <= secondary_defect < base + 1,
                (base, gap, time, "strict two-arm intercept band"))
        require(ray_value < base + 1 + gap * time,
                (base, gap, time, "neither secondary line is active"))
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "global_direction_optimum": "0", "global_intercept": "infinity",
        "actual_slope": str(gap), "secondary_intercept": str(base + 1),
        "initial_value": str(base + Fraction(1, 4)),
        "ray_value_rule": "a+c*t+E_B(t)",
        "secondary_defect_rule": "a+E_B(t)",
        "pair_defect_limit": "1",
        "secondary_minimizers": ["R_A", "R_B"],
        "secondary_minimizer_count": 2,
        "secondary_minimizer_base_cost": str(base + 1),
        "secondary_minimizer_direction_cost": str(gap),
        "late_cluster_points": ["R_B"],
        "late_cluster_point_count": 1,
        "invisible_secondary_minimizer": "R_A",
        "invisible_minimizer_never_optimal_at_finite_time": True,
        "all_late_optimal_transversals_converge_to": "R_B",
        "all_actual_edges_have_size_four": True,
        "direction_is_ell_one": True, "base_is_ell_one": False,
        "infinite_set_enumerated": False,
    }


def infinite_two_arm_audit() -> dict:
    times = tuple(map(Fraction, (0, "1/2", 1, "3/2", 2, 3, 4, 7,
                                 8, 15, 16, "31/2", 63)))
    certificates = [closed_form_certificate(arm, time)
                    for arm in ARMS for time in times]
    direct_checks = 0
    for arm in ARMS:
        for horizon in range(6):
            for time in map(Fraction, (0, "1/2", 1, 2, 7)):
                require(prefix_pair_value(arm, horizon, time)
                        == prefix_pair_direct(arm, horizon, time),
                        (arm, horizon, time, "pair prefix direct optimum"))
                direct_checks += 1
    canonical_checks = 0
    for arm in ARMS:
        for time in times:
            phase = phase_index(arm, time)
            for index in range(phase + 5):
                choice = canonical_pair_choice(arm, index, time)
                chosen = (right_base(index) if choice == "right" else
                          left_base(arm, index)
                          + time * left_direction(arm, index))
                require(chosen == pair_term(arm, index, time),
                        (arm, time, index, "canonical optimal pair choice"))
                canonical_checks += 1
    dominance = [strict_dominance_certificate(time) for time in times]
    parameters = ((0, 1), (2, 3), (Fraction(1, 2), Fraction(5, 7)),
                  (4, Fraction(1, 3)), (0, Fraction(7, 2)))
    parameter_certificates = [model_parameter_certificate(*pair)
                              for pair in parameters]
    coordinates = []
    for index in range(10):
        crossing = crossing_time("B", index)
        late_time = crossing + 1
        require(late_time > crossing
                and right_base(index) < left_base("B", index)
                + late_time * left_direction("B", index),
                "fixed B coordinate eventually chooses the right vertex")
        coordinates.append({
            "coordinate": index, "crossing_time": str(crossing),
            "strictly_later_test_time": str(late_time),
            "eventual_unique_choice": "right",
            "limit_coordinate_in_visible_secondary_minimizer": "right",
        })
    return {
        "model_rules": {
            "transversal_family": "R_product=R_A union R_B by pairwise unions of edges",
            "center_stars": "two disjoint round057 shared-center stars with parameters a,c",
            "right_base_both_arms": "2^(-(n+1))",
            "left_base_A": "2^(-(n+2))",
            "left_direction_A": "4^(-(n+1))",
            "crossing_time_A": "2^n",
            "left_base_B": "2^(-(n+3))",
            "left_direction_B": "2^(-1)*4^(-(n+1))",
            "crossing_time_B": "3*2^n",
            "pair_defect_A": "E_A(t)=1-2^(-(N+1))+t*4^(-N)/3",
            "pair_defect_B": "E_B(t)=1-3*2^(-(N+2))+t*4^(-N)/6",
            "ray_value": "F(t)=a+c*t+E_B(t)<a+c*t+E_A(t)",
            "visible_limit": "R_B=center_B together with all right pair vertices in B",
            "invisible_secondary_minimizer": "R_A=center_A together with all right pair vertices in A",
        },
        "closed_form_certificate_count": len(certificates),
        "closed_form_certificates": certificates,
        "geometric_tail_identity_check_count": 3 * len(certificates),
        "nonactivation_check_count": len(certificates),
        "residual_band_check_count": sum(row["residual_band_checked"]
                                          for row in certificates),
        "prefix_direct_check_count": direct_checks,
        "canonical_optimal_choice_check_count": canonical_checks,
        "strict_dominance_certificate_count": len(dominance),
        "strict_dominance_certificates": dominance,
        "termwise_order_check_count": sum(row["termwise_order_check_count"]
                                           for row in dominance),
        "parameter_certificate_count": len(parameter_certificates),
        "parameter_value_check_count": 4 * len(parameter_certificates),
        "parameter_certificates": parameter_certificates,
        "late_coordinate_certificate_count": len(coordinates),
        "late_coordinate_certificates": coordinates,
        "global_direction_optimum": "0", "global_intercept": "infinity",
        "actual_slope": "c", "secondary_intercept": "a+1",
        "finite_secondary_intercept": True,
        "secondary_minimizer_count": 2,
        "late_cluster_point_count": 1,
        "every_secondary_minimizer_is_a_cluster_point": False,
        "all_late_optimal_transversals_converge_to_R_B": True,
        "R_A_is_never_optimal_at_finite_time": True,
        "all_actual_edges_have_size_four": True,
        "infinite_sets_enumerated": False,
        "finite_prefixes_replace_general_proof": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_two_arm_audit()
    infinite = infinite_two_arm_audit()
    return {
        "secondary_cluster_sharpness_law": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "finite_secondary_intercept_required": True,
            "late_cluster_set_nonempty": True,
            "late_cluster_set_closed_and_compact": True,
            "late_cluster_set_contained_in_secondary_optimal_set": True,
            "cluster_set_is_intersection_of_closed_tails": True,
            "singleton_secondary_optimal_set_forces_convergence": True,
            "convergence_applies_to_every_optimal_selection_net": True,
            "nets_allowed_for_nonmetrizable_product_spaces": True,
            "metrizability_required": False,
            "general_converse_for_finite_secondary_optimal_sets_claimed": False,
        },
        "secondary_converse_counterexample": {
            "all_actual_edges_have_size_four": True,
            "strict_slope_gap": True,
            "finite_secondary_intercept": True,
            "secondary_optimal_set_has_exactly_two_points": True,
            "late_cluster_set_has_exactly_one_point": True,
            "one_secondary_minimizer_is_never_a_cluster_point": True,
            "invisible_minimizer_is_never_optimal_at_finite_time": True,
            "all_late_optimal_transversals_converge_to_the_other_minimizer": True,
            "exact_two_arm_phase_closed_forms": True,
            "strict_termwise_dominance_certificate": True,
            "direction_is_ell_one": True,
            "base_is_ell_one": False,
        },
        "finite_two_arm_audit": finite,
        "infinite_two_arm_audit": infinite,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
            "infinite_secondary_intercept_cluster_law_classified": False,
            "complete_converse_cluster_characterization_claimed": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "arbitrary_concave_function_representation_classified": False,
            "complete_optimal_set_horizon_stability_classification": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + infinite["violation_count"],
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.secondary-cluster-sharpness.witness.v1",
        "round": 59, "claim_ids": ["B01-T159", "B01-T160"],
        "claims": [
            "Under the round057 hypotheses with finite secondary intercept, the cluster set of any late optimal transversal net is the intersection of its closed tails, hence a nonempty compact subset of the secondary optimal set M_*. If M_* is a singleton, every such optimal selection net converges to that point in the product topology. Nets, not sequences, are used on arbitrary ground sets.",
            "For arbitrary real a>=0 and c>0, take two disjoint copies A,B of the shared-center binary-edge arm. Both use right base weights 2^(-n-1). Arm A uses left base 2^(-n-2) and left direction 4^(-n-1), with crossings 2^n; arm B halves both left weights, with crossings 3*2^n. Pairwise unions of A-edges and B-edges give a four-uniform hypergraph whose transversal family is the union of the two arm families. Then E_B(t)<E_A(t) for every finite t, while both arms have eta=c and gamma=a+1. The product has exactly two secondary minimizers R_A,R_B, but every late optimal selection lies in B and converges to R_B; R_A is never optimal and is not a cluster point. Finiteness of M_* therefore does not imply the converse cluster inclusion.",
        ],
        "main_module": "src/typeb/transport/branch01_secondary_cluster_sharpness.py",
        "independent_verifier": "测试/只读分支01第059轮二级聚点验证.py",
        "theorem": "文档/分支01/定理/横超射线值的二级聚点逆命题边界.md",
        "previous_round_witness": "见证/运输/branch01-secondary-optimal-convergence.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived finite two-arm identities, pair crossings, phases, geometric tails, exact minima and strict dominance certificates are constructed. Finite hypergraphs and transversals are separately named audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.secondary-cluster-sharpness.witness.v1", "schema")
    require(payload["round"] == 59
            and payload["claim_ids"] == ["B01-T159", "B01-T160"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 59, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "arm_pair_count": payload["result"]["finite_two_arm_audit"][
            "arm_pair_count"],
        "value_min_check_count": payload["result"]["finite_two_arm_audit"][
            "value_min_check_count"],
        "closed_form_certificate_count": payload["result"][
            "infinite_two_arm_audit"]["closed_form_certificate_count"],
        "strict_dominance_certificate_count": payload["result"][
            "infinite_two_arm_audit"]["strict_dominance_certificate_count"],
        "late_coordinate_certificate_count": payload["result"][
            "infinite_two_arm_audit"]["late_coordinate_certificate_count"],
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    require(not path.exists(), ("unique witness already exists", str(path)))
    payload = witness_payload(build_audit())
    raw = (json.dumps(payload, ensure_ascii=False, indent=2,
                      sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(raw)
    return {"status": "written", "witness": path_label(path),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "result_sha256": canonical_sha256(payload["result"])}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.verify + args.audit_json + args.write_witness == 1,
            "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    elif args.write_witness:
        print(json.dumps(write_unique_witness(args.witness), ensure_ascii=False,
                         sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
