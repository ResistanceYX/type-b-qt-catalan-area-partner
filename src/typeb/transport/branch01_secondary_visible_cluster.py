"""Branch 01 round 060: visible cluster sets and arbitrary finite realization.

The general topology and the multi-arm realization are proved in this round's
theorem document. Finite multi-arm targets are separately named exhaustive
audits. The infinite model uses proof-derived crossings, phases, geometric
tails, strict dominance, fixed coordinates and cyclic-subsequence certificates;
no infinite set is enumerated. No saved target, solver, witness fitting, or
coefficient search is used.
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
WITNESS = ROOT / "见证/运输/branch01-secondary-visible-cluster.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "2517501bee2fc73eceed25c01655925f4fac443aff5c9f211778857ecfb3535e"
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


def finite_multi_arm_audit() -> dict:
    """Exhaustive finite targets audit groupwise-union branches and minima."""
    counts = {
        "system_count": 0,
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
    size_families = []
    for arm_count in (2, 3):
        size_families.extend((arm_count, sizes) for sizes in
                             itertools.product((1, 2), repeat=arm_count))
    size_families.append((4, (1, 1, 1, 1)))
    for arm_count, sizes in size_families:
        subsets = tuple(compact.bitmask_subsets(size) for size in sizes)
        hypergraphs = tuple(compact.bitmask_hypergraphs(size) for size in sizes)
        total_size = sum(sizes)
        offsets = tuple(sum(sizes[:index]) for index in range(arm_count))
        product_subsets = compact.bitmask_subsets(total_size)
        for edges_by_arm in itertools.product(*hypergraphs):
            transversals_by_arm = tuple(
                tuple(s for s in subsets[i] if compact.hits_all(s, edges_by_arm[i]))
                for i in range(arm_count))
            counts["system_count"] += 1
            counts["arm_hypergraph_total"] += arm_count
            cross_edges = tuple(
                tuple(offsets[i] + vertex for i in range(arm_count)
                      for vertex in edge_group[i])
                for edge_group in itertools.product(*edges_by_arm)
            )
            counts["cross_edge_total"] += len(cross_edges)
            product_transversals = tuple(
                s for s in product_subsets if compact.hits_all(s, cross_edges))
            expected = []
            for selected in product_subsets:
                restrictions = tuple(
                    tuple(v - offsets[i] for v in selected
                          if offsets[i] <= v < offsets[i] + sizes[i])
                    for i in range(arm_count))
                if any(restrictions[i] in transversals_by_arm[i]
                       for i in range(arm_count)):
                    expected.append(selected)
            require(set(product_transversals) == set(expected),
                    (arm_count, sizes, "groupwise-union branch law"))
            counts["branch_law_check_count"] += 1
            counts["product_transversal_total"] += len(product_transversals)

            base_weights = tuple(Fraction(1 + i % 3) for i in range(total_size))
            direction_weights = tuple(Fraction((i + 1) % 2)
                                      for i in range(total_size))
            arm_base = tuple(base_weights[offsets[i]:offsets[i] + sizes[i]]
                             for i in range(arm_count))
            arm_direction = tuple(
                direction_weights[offsets[i]:offsets[i] + sizes[i]]
                for i in range(arm_count))
            rows_by_arm = tuple(secondary.cost_rows(
                transversals_by_arm[i], arm_base[i], arm_direction[i])
                for i in range(arm_count))
            product_rows = secondary.cost_rows(
                product_transversals, base_weights, direction_weights)
            all_costs = tuple({
                s: (w, v) for s, w, v in secondary.cost_rows(
                    subsets[i], arm_base[i], arm_direction[i])}
                for i in range(arm_count))
            for selected, base, direction in product_rows:
                restrictions = tuple(
                    tuple(v - offsets[i] for v in selected
                          if offsets[i] <= v < offsets[i] + sizes[i])
                    for i in range(arm_count))
                require(base == sum((all_costs[i][restrictions[i]][0]
                                     for i in range(arm_count)), Fraction(0))
                        and direction == sum((all_costs[i][restrictions[i]][1]
                                              for i in range(arm_count)), Fraction(0)),
                        (selected, "multi-arm cost additivity"))
                counts["cost_additivity_check_count"] += 1
            for time in map(Fraction, (0, "1/2", 2)):
                product_value = secondary.ray_value(product_rows, time)
                arm_value = min(secondary.ray_value(rows_by_arm[i], time)
                                for i in range(arm_count))
                require(product_value == arm_value,
                        (arm_count, sizes, time, "minimum of arm values"))
                counts["value_min_check_count"] += 1

            (_, _, eta, gamma, horizon) = secondary.actual_parameters(product_rows)
            secondary_rows = [row for row in product_rows
                              if row[1] == gamma and row[2] == eta]
            late_time = horizon + 1
            late_value = secondary.ray_value(product_rows, late_time)
            for _, base, direction in secondary_rows:
                require(secondary.line_cost(base, direction, late_time) == late_value,
                        "finite late secondary minimizer is optimal")
                counts["finite_late_secondary_activation_check_count"] += 1
            counts["finite_secondary_minimizer_total"] += len(secondary_rows)
    counts.update({
        "system_count_by_arm_count": {"2": 100, "3": 1000, "4": 16},
        "arm_universe_sizes": {"2": [1, 2], "3": [1, 2], "4": [1]},
        "finite_visible_set_equals_secondary_optimal_set_at_a_late_time": True,
        "finite_activation_exported_to_infinite_models": False,
        "finite_enumeration_replaces_general_proof": False,
    })
    require(counts["system_count"] == 1116, counts["system_count"])
    return counts


def require_arm(arm: str) -> None:
    require(arm in ARMS, arm)


def right_base(index: int) -> Fraction:
    require(type(index) is int and index >= 0, index)
    return Fraction(1, 1 << (index + 1))


def left_base(arm: str, index: int) -> Fraction:
    require_arm(arm)
    require(type(index) is int and index >= 0, index)
    return Fraction(1, 1 << (index + (2 if arm == "A" else 3)))


def left_direction(arm: str, index: int) -> Fraction:
    require_arm(arm)
    require(type(index) is int and index >= 0, index)
    value = Fraction(1, 1 << (2 * index + 2))
    return value if arm == "A" else value / 2


def crossing_time(arm: str, index: int) -> Fraction:
    require_arm(arm)
    require(type(index) is int and index >= 0, index)
    return Fraction((1 if arm == "A" else 3) * (1 << index))


def pair_term(arm: str, index: int, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(time >= 0, time)
    left = left_base(arm, index) + time * left_direction(arm, index)
    right = right_base(index)
    require(time != crossing_time(arm, index) or left == right,
            (arm, index, time, "crossing-time equality"))
    return min(left, right)


def phase_index(arm: str, time: Fraction) -> int:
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
            total += (left_base(arm, index) + time * left_direction(arm, index)
                      if mask & (1 << index) else right_base(index))
        choices.append(total)
    return min(choices)


def left_tail_base(arm: str, cutoff: int) -> Fraction:
    require_arm(arm)
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    return Fraction(1, 1 << (cutoff + (1 if arm == "A" else 2)))


def left_tail_direction(arm: str, cutoff: int) -> Fraction:
    require_arm(arm)
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    return Fraction(1, (3 if arm == "A" else 6) * (1 << (2 * cutoff)))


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
        "pair_defect_value": str(value), "distance_to_limit": str(residual),
        "distance_strictly_positive": True,
        "residual_band_checked": phase >= 1,
        "residual_lower_bound": None if lower is None else str(lower),
        "residual_upper_bound": None if upper is None else str(upper),
        "geometric_tail_cutoffs": list(cutoffs), "infinite_set_enumerated": False,
    }


def canonical_pair_choice(arm: str, index: int, time: Fraction) -> str:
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
    require(lower > 0, (time, index, term_a, term_b, "strict one-coordinate gap"))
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


def require_visible_specification(arm_count: int, visible_arms) -> tuple:
    require(type(arm_count) is int and arm_count >= 1, arm_count)
    require(type(visible_arms) is tuple, visible_arms)
    require(visible_arms and tuple(sorted(set(visible_arms))) == visible_arms,
            visible_arms)
    require(all(type(i) is int and 1 <= i <= arm_count for i in visible_arms),
            (arm_count, visible_arms))
    return visible_arms


def model_parameter_certificate(base: Fraction, gap: Fraction, arm_count: int,
                                visible_arms: tuple) -> dict:
    base = Fraction(base)
    gap = Fraction(gap)
    visible_arms = require_visible_specification(arm_count, visible_arms)
    require(base >= 0 and gap > 0, (base, gap))
    hidden_arms = tuple(i for i in range(1, arm_count + 1)
                        if i not in visible_arms)
    for time in map(Fraction, (0, 1, 2, 7)):
        value_a = closed_pair_defect("A", time)
        value_b = closed_pair_defect("B", time)
        ray_value = base + gap * time + value_b
        secondary_defect = ray_value - gap * time
        require(value_b < value_a and secondary_defect == base + value_b
                and base <= secondary_defect < base + 1,
                (base, gap, time, "strict multi-arm intercept band"))
        require(ray_value < base + 1 + gap * time,
                (base, gap, time, "no secondary line is active"))
    visible_count = len(visible_arms)
    direction_total = (arm_count * gap + Fraction(len(hidden_arms), 3)
                       + Fraction(visible_count, 6))
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "arm_count": arm_count,
        "visible_arms": list(visible_arms), "hidden_arms": list(hidden_arms),
        "visible_count": visible_count,
        "global_direction_optimum": "0", "global_intercept": "infinity",
        "actual_slope": str(gap), "secondary_intercept": str(base + 1),
        "initial_value": str(base + Fraction(1, 4)),
        "ray_value_rule": "a+c*t+E_B(t)",
        "secondary_defect_rule": "a+E_B(t)", "pair_defect_limit": "1",
        "secondary_minimizers": [f"R_{i}" for i in range(1, arm_count + 1)],
        "secondary_minimizer_count": arm_count,
        "secondary_minimizer_base_cost": str(base + 1),
        "secondary_minimizer_direction_cost": str(gap),
        "visible_cluster_points": [f"R_{i}" for i in visible_arms],
        "visible_cluster_point_count": visible_count,
        "invisible_secondary_minimizers": [f"R_{i}" for i in hidden_arms],
        "hidden_center_coordinates_vanish_at_positive_time_optima": True,
        "common_limit_for_all_late_optimal_nets": (
            f"R_{visible_arms[0]}" if visible_count == 1 else None),
        "all_late_optimal_nets_have_a_common_limit": visible_count == 1,
        "cyclic_sequence_cluster_point_count": visible_count,
        "cyclic_sequence_converges": visible_count == 1,
        "all_actual_edges_have_size": 2 * arm_count,
        "direction_weight_total": str(direction_total),
        "direction_is_ell_one": True, "base_is_ell_one": False,
        "infinite_set_enumerated": False,
    }


def cyclic_sequence_certificate(arm_count: int, visible_arms: tuple) -> dict:
    visible_arms = require_visible_specification(arm_count, visible_arms)
    visible_count = len(visible_arms)
    schedule = tuple(range(1, 4 * visible_count + 4))
    active = tuple(visible_arms[(time - 1) % visible_count] for time in schedule)
    require(all(active[time - 1] == visible_arms[(time - 1) % visible_count]
                for time in schedule), "cyclic active-arm schedule")
    subsequences = []
    choice_checks = 0
    for position, arm in enumerate(visible_arms):
        times = tuple(position + 1 + step * visible_count for step in range(4))
        for time in times:
            require(active[time - 1] == arm, (arm, time, "congruence subsequence"))
            phase = phase_index("B", Fraction(time))
            for index in range(phase + 2):
                choice = canonical_pair_choice("B", index, Fraction(time))
                chosen = (right_base(index) if choice == "right" else
                          left_base("B", index)
                          + time * left_direction("B", index))
                require(chosen == pair_term("B", index, Fraction(time)),
                        (arm, time, index, "cyclic canonical optimum"))
                choice_checks += 1
        subsequences.append({
            "visible_arm": arm, "residue_position": position,
            "modulus": visible_count, "sampled_times": list(times),
            "times_tend_to_infinity_by_the_congruence_rule": True,
            "fixed_coordinates_eventually_agree_with": f"R_{arm}",
        })
    return {
        "arm_count": arm_count, "visible_arms": list(visible_arms),
        "time_rule": "t_q=q for integer q>=1",
        "active_arm_rule": "j_((q-1) mod k)",
        "scheduled_time_check_count": len(schedule),
        "subsequence_certificate_count": len(subsequences),
        "subsequence_optimal_choice_check_count": choice_checks,
        "subsequences": subsequences,
        "cluster_points": [f"R_{i}" for i in visible_arms],
        "cluster_point_count": visible_count,
        "sequence_converges": visible_count == 1,
        "all_visible_points_realized_by_one_sequence": True,
        "infinite_set_enumerated": False,
    }


PARAMETER_CONFIGURATIONS = (
    (0, 1, 1, (1,)),
    (2, 3, 2, (2,)),
    (Fraction(1, 2), Fraction(5, 7), 3, (1, 3)),
    (4, Fraction(1, 3), 4, (2, 4)),
    (0, Fraction(7, 2), 5, (1, 2, 3, 4, 5)),
    (3, 2, 6, (2, 5)),
)


def infinite_multi_arm_audit() -> dict:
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
                          left_base(arm, index) + time * left_direction(arm, index))
                require(chosen == pair_term(arm, index, time),
                        (arm, time, index, "canonical optimal pair choice"))
                canonical_checks += 1
    dominance = [strict_dominance_certificate(time) for time in times]
    parameter_certificates = [model_parameter_certificate(*configuration)
                              for configuration in PARAMETER_CONFIGURATIONS]
    cyclic_certificates = [cyclic_sequence_certificate(configuration[2],
                                                        configuration[3])
                           for configuration in PARAMETER_CONFIGURATIONS]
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
            "transversal_family": "a global transversal has at least one arm restriction that is a transversal",
            "cross_edges": "one union E_1 union ... union E_m for every tuple of arm edges",
            "center_stars": "m disjoint round057 shared-center stars with parameters a,c",
            "right_base_both_arms": "2^(-(n+1))",
            "left_base_A": "2^(-(n+2))", "left_direction_A": "4^(-(n+1))",
            "crossing_time_A": "2^n", "left_base_B": "2^(-(n+3))",
            "left_direction_B": "2^(-1)*4^(-(n+1))", "crossing_time_B": "3*2^n",
            "pair_defect_A": "E_A(t)=1-2^(-(N+1))+t*4^(-N)/3",
            "pair_defect_B": "E_B(t)=1-3*2^(-(N+2))+t*4^(-N)/6",
            "ray_value": "F(t)=a+c*t+E_B(t)<a+c*t+E_A(t)",
            "secondary_minimizers": "R_i=center_i together with all right pair vertices in arm i",
            "visible_cluster_set": "{R_i:i in J}",
            "cyclic_sequence": "integer times and visible arms in a fixed cyclic order",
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
        "cyclic_sequence_certificate_count": len(cyclic_certificates),
        "cyclic_sequence_certificates": cyclic_certificates,
        "cyclic_subsequence_certificate_count": sum(
            row["subsequence_certificate_count"] for row in cyclic_certificates),
        "cyclic_subsequence_optimal_choice_check_count": sum(
            row["subsequence_optimal_choice_check_count"] for row in cyclic_certificates),
        "late_coordinate_certificate_count": len(coordinates),
        "late_coordinate_certificates": coordinates,
        "global_direction_optimum": "0", "global_intercept": "infinity",
        "actual_slope": "c", "secondary_intercept": "a+1",
        "finite_secondary_intercept": True,
        "strict_slope_gap": True, "direction_is_ell_one": True,
        "base_is_ell_one": False, "infinite_sets_enumerated": False,
        "finite_prefixes_replace_general_proof": False, "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_multi_arm_audit()
    infinite = infinite_multi_arm_audit()
    return {
        "visible_cluster_law": {
            "arbitrary_nonempty_ground_set": True, "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "finite_secondary_intercept_required": True,
            "each_finite_time_optimal_set_nonempty_compact": True,
            "visible_cluster_set_nonempty_compact": True,
            "visible_cluster_set_contained_in_secondary_optimal_set": True,
            "visible_set_is_intersection_of_all_optimal_closed_tails": True,
            "visible_set_equals_union_of_all_optimal_selection_cluster_sets": True,
            "visible_set_equals_points_realized_by_convergent_optimal_nets": True,
            "single_net_converges_iff_cluster_set_is_singleton": True,
            "singleton_visible_set_iff_all_nets_have_a_common_limit": True,
            "individual_convergence_of_all_nets_does_not_force_common_limit": True,
            "nets_allowed_for_nonmetrizable_product_spaces": True,
            "metrizability_required": False,
        },
        "finite_realization_law": {
            "arbitrary_positive_integer_arm_count": True,
            "arbitrary_nonempty_visible_subset": True,
            "secondary_optimal_set_has_exactly_m_points": True,
            "visible_cluster_set_is_exactly_the_selected_subset": True,
            "one_ordinary_optimal_sequence_realizes_every_visible_point": True,
            "all_actual_edges_have_size_2m": True,
            "strict_slope_gap": True, "finite_secondary_intercept": True,
            "direction_is_ell_one": True, "base_is_ell_one": False,
            "round059_is_m_two_and_one_visible_point_special_case": True,
            "complete_inverse_characterization_for_arbitrary_existing_models_claimed": False,
        },
        "finite_multi_arm_audit": finite,
        "infinite_multi_arm_audit": infinite,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
            "infinite_secondary_intercept_cluster_law_classified": False,
            "complete_inverse_characterization_for_arbitrary_existing_models": False,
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
        "schema": "typeb.branch01.secondary-visible-cluster.witness.v1",
        "round": 60, "claim_ids": ["B01-T161", "B01-T162"],
        "claims": [
            "Under the round057 hypotheses with finite secondary intercept, let M(t) be the nonempty compact optimal transversal set at finite time t and V=intersection_{T>0} closure(union_{t>=T}M(t)). Then V is nonempty compact, is contained in M_*, equals the union of cluster sets of all late optimal selection nets, and equals the set of limits of convergent late optimal selection nets. A single such net converges iff its cluster set is a singleton. All late optimal selection nets have one common limit R_* iff V={R_*}; individual convergence without a common limit does not imply that V is a singleton. Nets are used on arbitrary nonmetrizable ground-set products.",
            "For every integer m>=1, every nonempty J subset of {1,...,m}, and arbitrary a>=0,c>0, take m disjoint A/B arms from round059, with B exactly on J. For every tuple of arm edges add one union edge, producing a (2m)-uniform hypergraph and the branch law that a global transversal is transversal on at least one arm. Since E_B(t)<E_A(t) at every finite t and both arm defects tend to 1, the model has lambda=0, beta=infinity, eta=c, gamma=a+1, exactly m secondary minimizers R_i, and visible cluster set exactly {R_j:j in J}. At integer times q>=1, cycle through J in a fixed order and choose the canonical optimum in that arm; one ordinary optimal sequence has cluster set exactly {R_j:j in J}. This is a uniform finite realization, not a complete inverse characterization for arbitrary existing models.",
        ],
        "main_module": "src/typeb/transport/branch01_secondary_visible_cluster.py",
        "independent_verifier": "测试/只读分支01第060轮可见聚点验证.py",
        "theorem": "文档/分支01/定理/横超射线值的可见聚点集与有限实现.md",
        "previous_round_witness": "见证/运输/branch01-secondary-cluster-sharpness.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived finite multi-arm identities, pair crossings, phases, geometric tails, exact minima, strict dominance, fixed coordinates and cyclic-subsequence certificates are constructed. Finite hypergraphs and transversals are separately named exhaustive audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.secondary-visible-cluster.witness.v1",
            "schema")
    require(payload["round"] == 60
            and payload["claim_ids"] == ["B01-T161", "B01-T162"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 60, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "system_count": payload["result"]["finite_multi_arm_audit"]["system_count"],
        "cross_edge_total": payload["result"]["finite_multi_arm_audit"]["cross_edge_total"],
        "product_transversal_total": payload["result"]["finite_multi_arm_audit"][
            "product_transversal_total"],
        "closed_form_certificate_count": payload["result"]["infinite_multi_arm_audit"][
            "closed_form_certificate_count"],
        "strict_dominance_certificate_count": payload["result"]["infinite_multi_arm_audit"][
            "strict_dominance_certificate_count"],
        "cyclic_sequence_certificate_count": payload["result"]["infinite_multi_arm_audit"][
            "cyclic_sequence_certificate_count"],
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
