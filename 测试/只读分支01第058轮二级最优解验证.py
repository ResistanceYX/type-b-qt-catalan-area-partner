"""Independent standard-library replay for branch 01 round 058.

Combination-based enumeration, direct subset costs, left/right products, dyadic
crossings and independent geometric-tail arithmetic are used. The ordinary audit
reads no repository file and imports no project module. Only --verify reads JSON.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-secondary-optimal-convergence.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "5d857da37928b40166f26a3d53fed0da2316a0e5277ef1de2e0f0304920b3508"
)


class VerificationError(RuntimeError):
    pass


def require(condition, detail):
    if not condition:
        raise VerificationError(detail)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value):
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path):
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def independent_subsets(size):
    return tuple(combo for cardinality in range(size + 1)
                 for combo in itertools.combinations(range(size), cardinality))


def independent_hypergraphs(size):
    edges = independent_subsets(size)[1:]
    return tuple(combo for cardinality in range(len(edges) + 1)
                 for combo in itertools.combinations(edges, cardinality))


def independent_hits(selected, edges):
    return all(any(vertex in selected for vertex in edge) for edge in edges)


def independent_cost(selected, weights):
    total = Fraction(0)
    for vertex in selected:
        if weights[vertex] is None:
            return None
        total += Fraction(weights[vertex])
    return total


def independent_line(base, direction, time):
    time = Fraction(time)
    if base is None or (time > 0 and direction is None):
        return None
    return base + (Fraction(0) if direction is None else time * direction)


def independent_min(values):
    finite = [value for value in values if value is not None]
    return min(finite) if finite else None


def independent_rows(transversals, base, direction):
    return [(selected, independent_cost(selected, base),
             independent_cost(selected, direction)) for selected in transversals]


def independent_value(rows, time):
    value = independent_min(independent_line(base, direction, time)
                            for _, base, direction in rows)
    require(value is not None, ("finite value", time))
    return value


def independent_parameters(rows):
    global_slope = min(direction for _, _, direction in rows
                       if direction is not None)
    eta = min(direction for _, base, direction in rows
              if base is not None and direction is not None)
    gamma = independent_min(base for _, base, direction in rows
                            if base is not None and direction == eta)
    require(gamma is not None, "finite-target eta attainment")
    horizon = Fraction(0)
    for _, base, direction in rows:
        if base is None or direction is None:
            continue
        require(direction >= eta, "actual-slope minimum")
        if direction == eta:
            require(base >= gamma, "secondary intercept minimum")
        else:
            horizon = max(horizon, Fraction(0),
                          (gamma - base) / (direction - eta))
    return global_slope, eta, gamma, horizon


def finite_cluster_audit():
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "extended_weighted_instance_count": 0,
        "finite_ray_feasible_instance_count": 0,
        "infeasible_instance_count": 0,
        "feasible_transversal_total": 0,
        "secondary_optimal_transversal_total": 0,
        "strict_slope_gap_instance_count": 0,
        "positive_time_value_check_count": 0,
        "optimal_transversal_check_count": 0,
        "base_cost_bound_check_count": 0,
        "direction_excess_bound_check_count": 0,
        "defect_decomposition_check_count": 0,
        "late_optimal_transversal_check_count": 0,
        "late_secondary_optimality_check_count": 0,
        "weighted_direction_excess_vanishing_check_count": 0,
        "violation_count": 0,
    }
    alphabet = (Fraction(0), Fraction(1), None)
    for size in (1, 2, 3):
        counts["universe_size_total"] += size
        subsets = independent_subsets(size)
        for edges in independent_hypergraphs(size):
            counts["hypergraph_count"] += 1
            transversals = tuple(selected for selected in subsets
                                 if independent_hits(selected, edges))
            for base_weights in itertools.product(alphabet, repeat=size):
                for direction_weights in itertools.product(alphabet, repeat=size):
                    counts["extended_weighted_instance_count"] += 1
                    rows = independent_rows(transversals, base_weights,
                                            direction_weights)
                    if not any(base is not None and direction is not None
                               for _, base, direction in rows):
                        counts["infeasible_instance_count"] += 1
                        continue
                    counts["finite_ray_feasible_instance_count"] += 1
                    counts["feasible_transversal_total"] += len(rows)
                    global_slope, eta, gamma, horizon = independent_parameters(rows)
                    counts["secondary_optimal_transversal_total"] += sum(
                        base == gamma and direction == eta
                        for _, base, direction in rows)
                    counts["strict_slope_gap_instance_count"] += global_slope < eta
                    times = sorted({Fraction(1, 3), Fraction(1), Fraction(2),
                                    horizon + 1, horizon + 2})
                    for time in times:
                        value = independent_value(rows, time)
                        defect = value - eta * time
                        require(0 <= defect <= gamma,
                                "independent secondary defect bound")
                        counts["positive_time_value_check_count"] += 1
                        for _, base, direction in rows:
                            if (base is None or direction is None
                                    or independent_line(base, direction, time) != value):
                                continue
                            excess = direction - eta
                            weighted = time * excess
                            require(0 <= base <= defect,
                                    "independent optimal base bound")
                            require(0 <= excess <= defect / time <= gamma / time,
                                    "independent direction excess bound")
                            require(defect == base + weighted,
                                    "independent defect decomposition")
                            counts["optimal_transversal_check_count"] += 1
                            counts["base_cost_bound_check_count"] += 1
                            counts["direction_excess_bound_check_count"] += 1
                            counts["defect_decomposition_check_count"] += 1
                            if time > horizon:
                                require((base, direction) == (gamma, eta),
                                        "independent late secondary optimum")
                                require(weighted == 0 and defect == gamma,
                                        "independent late weighted excess")
                                counts["late_optimal_transversal_check_count"] += 1
                                counts["late_secondary_optimality_check_count"] += 1
                                counts[
                                    "weighted_direction_excess_vanishing_check_count"
                                ] += 1
    counts.update({
        "universe_sizes": [1, 2, 3],
        "weight_alphabet": [0, 1, "infinity"],
        "positive_times_only": True,
        "finite_targets_eventually_activate_the_asymptote": True,
        "finite_activation_exported_to_infinite_models": False,
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def right_base_independent(index):
    require(type(index) is int and index >= 0, index)
    return Fraction(1, 2 ** (index + 1))


def left_base_independent(index):
    require(type(index) is int and index >= 0, index)
    return Fraction(1, 2 ** (index + 2))


def left_direction_independent(index):
    require(type(index) is int and index >= 0, index)
    return Fraction(1, 4 ** (index + 1))


def crossing_independent(index):
    require(type(index) is int and index >= 0, index)
    return Fraction(2 ** index)


def pair_term_independent(index, time):
    time = Fraction(time)
    require(time >= 0, time)
    left = left_base_independent(index) + time * left_direction_independent(index)
    right = right_base_independent(index)
    require(time != crossing_independent(index) or left == right,
            (index, time, "independent crossing"))
    return min(left, right)


def phase_independent(time):
    time = Fraction(time)
    require(time >= 0, time)
    phase = 0
    upper = Fraction(1)
    while upper <= time:
        upper += upper
        phase += 1
    return phase


def closed_pair_defect_independent(time):
    time = Fraction(time)
    phase = phase_independent(time)
    intercept = 1 - Fraction(1, 2 ** (phase + 1))
    slope = Fraction(1, 3 * 4 ** phase)
    return intercept + time * slope


def prefix_pair_value_independent(horizon, time):
    require(type(horizon) is int and horizon >= 0, horizon)
    return sum((pair_term_independent(index, time) for index in range(horizon)),
               Fraction(0))


def prefix_pair_product_independent(horizon, time):
    time = Fraction(time)
    require(type(horizon) is int and horizon >= 0 and time >= 0,
            (horizon, time))
    candidates = []
    for choices in itertools.product((False, True), repeat=horizon):
        total = Fraction(0)
        for index, choose_left in enumerate(choices):
            total += (left_base_independent(index)
                      + time * left_direction_independent(index)
                      if choose_left else right_base_independent(index))
        candidates.append(total)
    return min(candidates)


def tail_base_independent(cutoff):
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    return Fraction(1, 2 ** (cutoff + 1))


def tail_direction_independent(cutoff):
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    return Fraction(1, 3 * 4 ** cutoff)


def closed_form_certificate_independent(time):
    time = Fraction(time)
    phase = phase_independent(time)
    value = closed_pair_defect_independent(time)
    cutoffs = (phase, phase + 1, phase + 4)
    for cutoff in cutoffs:
        prefix = prefix_pair_value_independent(cutoff, time)
        tail = tail_base_independent(cutoff) + time * tail_direction_independent(cutoff)
        require(prefix + tail == value,
                (time, cutoff, "independent geometric tail"))
    residual = 1 - value
    require(residual > 0, "independent nonactivation")
    if phase >= 1:
        lower = Fraction(1, 3 * 2 ** (phase + 1))
        upper = Fraction(1, 3 * 2 ** phase)
        require(lower < residual <= upper,
                (time, phase, residual, lower, upper))
    else:
        lower = upper = None
    return {
        "time": str(time), "phase": phase,
        "pair_defect_value": str(value),
        "distance_to_limit": str(residual),
        "distance_strictly_positive": True,
        "residual_band_checked": phase >= 1,
        "residual_lower_bound": None if lower is None else str(lower),
        "residual_upper_bound": None if upper is None else str(upper),
        "geometric_tail_cutoffs": list(cutoffs),
        "infinite_set_enumerated": False,
    }


def canonical_choice_independent(index, time):
    return "right" if index < phase_independent(time) else "left"


def model_parameter_certificate_independent(base, gap):
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0, (base, gap))
    for time in map(Fraction, (0, 1, 2, 7)):
        pair_value = closed_pair_defect_independent(time)
        ray_value = base + gap * time + pair_value
        defect = ray_value - gap * time
        require(base <= defect < base + 1,
                (base, gap, time, "independent strict intercept band"))
        require(defect == base + pair_value, "independent parameter decomposition")
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "global_direction_optimum": "0", "global_intercept": "infinity",
        "actual_slope": str(gap), "secondary_intercept": str(base + 1),
        "initial_value": str(base + Fraction(1, 2)),
        "ray_value_rule": "a+c*t+E(t)",
        "secondary_defect_rule": "a+E(t)",
        "pair_defect_limit": "1",
        "unique_secondary_minimizer": "center_and_all_right_pair_vertices",
        "unique_secondary_minimizer_base_cost": str(base + 1),
        "unique_secondary_minimizer_direction_cost": str(gap),
        "unique_secondary_minimizer_activated_at_finite_time": False,
        "all_late_optimal_transversals_converge_to_it": True,
        "all_actual_edges_have_size_two": True,
        "direction_is_ell_one": True, "base_is_ell_one": False,
        "infinite_set_enumerated": False,
    }


def infinite_nonactivation_audit():
    times = tuple(map(Fraction, (0, "1/2", 1, "3/2", 2, 3, 4, 7,
                                 8, 15, 16, "31/2", 63)))
    certificates = [closed_form_certificate_independent(time) for time in times]
    direct_checks = 0
    for horizon in range(6):
        for time in map(Fraction, (0, "1/2", 1, 2, 7)):
            require(prefix_pair_value_independent(horizon, time)
                    == prefix_pair_product_independent(horizon, time),
                    (horizon, time, "independent pair product"))
            direct_checks += 1
    canonical_checks = 0
    for time in times:
        phase = phase_independent(time)
        for index in range(phase + 5):
            choice = canonical_choice_independent(index, time)
            if choice == "right":
                chosen = right_base_independent(index)
            else:
                chosen = (left_base_independent(index)
                          + time * left_direction_independent(index))
            require(chosen == pair_term_independent(index, time),
                    (time, index, "independent canonical choice"))
            canonical_checks += 1
    parameters = ((0, 1), (2, 3), (Fraction(1, 2), Fraction(5, 7)),
                  (4, Fraction(1, 3)), (0, Fraction(7, 2)))
    parameter_certificates = [model_parameter_certificate_independent(*pair)
                              for pair in parameters]
    coordinates = []
    for index in range(10):
        crossing = crossing_independent(index)
        later = crossing + 1
        require(later > crossing
                and right_base_independent(index) < left_base_independent(index)
                + later * left_direction_independent(index),
                "independent eventual right coordinate")
        coordinates.append({
            "coordinate": index, "crossing_time": str(crossing),
            "strictly_later_test_time": str(later),
            "eventual_unique_choice": "right",
            "limit_coordinate_in_unique_secondary_minimizer": "right",
        })
    return {
        "model_rules": {
            "center_star": "round057 shared-center star with parameters a,c",
            "right_base": "2^(-(n+1))",
            "left_base": "2^(-(n+2))",
            "left_direction": "4^(-(n+1))",
            "crossing_time": "2^n",
            "phase": "N=0 on [0,1); N>=1 on [2^(N-1),2^N)",
            "pair_defect": "E(t)=1-2^(-(N+1))+t*4^(-N)/3",
            "ray_value": "F(t)=a+c*t+E(t)",
            "secondary_defect": "H(t)=a+E(t)",
            "canonical_optimal_choice": "right for n<N and left for n>=N",
        },
        "closed_form_certificate_count": len(certificates),
        "closed_form_certificates": certificates,
        "geometric_tail_identity_check_count": 3 * len(certificates),
        "nonactivation_check_count": len(certificates),
        "residual_band_check_count": sum(row["residual_band_checked"]
                                          for row in certificates),
        "prefix_direct_check_count": direct_checks,
        "canonical_optimal_choice_check_count": canonical_checks,
        "parameter_certificate_count": len(parameter_certificates),
        "parameter_value_check_count": 4 * len(parameter_certificates),
        "parameter_certificates": parameter_certificates,
        "late_coordinate_certificate_count": len(coordinates),
        "late_coordinate_certificates": coordinates,
        "global_direction_optimum": "0", "global_intercept": "infinity",
        "actual_slope": "c", "secondary_intercept": "a+1",
        "finite_secondary_intercept": True,
        "unique_secondary_minimizer_exists": True,
        "unique_secondary_minimizer_is_the_limit_of_all_optimal_selections": True,
        "asymptote_activated_at_some_finite_time": False,
        "infinite_sets_enumerated": False,
        "finite_prefixes_replace_general_proof": False,
        "violation_count": 0,
    }


def build_audit():
    finite = finite_cluster_audit()
    infinite = infinite_nonactivation_audit()
    return {
        "secondary_optimal_cluster_law": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "finite_secondary_intercept_required": True,
            "secondary_optimal_set_nonempty": True,
            "every_cluster_point_of_late_optimal_transversals_is_secondary_optimal": True,
            "base_costs_converge_to_secondary_intercept": True,
            "direction_costs_converge_to_actual_slope": True,
            "time_times_direction_excess_converges_to_zero": True,
            "every_secondary_minimizer_is_a_cluster_point_claimed": False,
            "finite_time_asymptote_activation_claimed": False,
            "nets_allowed_for_nonmetrizable_product_spaces": True,
        },
        "finite_nonactivation_boundary": {
            "all_actual_edges_have_size_two": True,
            "strict_slope_gap": True,
            "finite_secondary_intercept": True,
            "unique_secondary_minimizer": True,
            "all_late_optimal_transversals_converge_to_unique_minimizer": True,
            "unique_minimizer_never_active_at_finite_time": True,
            "exact_dyadic_phase_closed_form": True,
            "direction_is_ell_one": True,
            "base_is_ell_one": False,
        },
        "finite_cluster_audit": finite,
        "infinite_nonactivation_audit": infinite,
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


def witness_payload(result):
    return {
        "schema": "typeb.branch01.secondary-optimal-convergence.witness.v1",
        "round": 58, "claim_ids": ["B01-T157", "B01-T158"],
        "claims": [
            "Under the round057 hypotheses, assume the secondary intercept gamma is finite and let M_* be the nonempty set of transversals with base cost gamma and direction cost eta. For any net of times tending to infinity and any optimal transversal selections, every cluster point in the compact transversal space belongs to M_*. Moreover base costs tend to gamma, direction costs tend to eta, and time times the nonnegative direction excess tends to zero. The proof uses H<=gamma, compact subnets, lower semicontinuity, and finite base cost at the cluster point to recover the reverse direction bound. No converse inclusion or finite-time activation is asserted.",
            "For arbitrary real a>=0 and c>0, add to the shared-center star disjoint binary edges {p_n,q_n} with w(q_n)=2^(-n-1), w(p_n)=2^(-n-2), v(p_n)=4^(-n-1), and v(q_n)=0. Then lambda=0, beta=infinity, eta=c, gamma=a+1, and F(t)=a+c*t+E(t), where E is the sum of pair minima. If N=0 for 0<=t<1 and N>=1 for 2^(N-1)<=t<2^N, then E(t)=1-2^(-N-1)+t*4^(-N)/3. Thus E(t)<1 for every finite t but E(t) tends to 1. The unique secondary minimizer is the center together with all q_n; every late optimal selection converges to it, yet it is never optimal at a finite time. Finite secondary intercept therefore does not imply finite-time activation of the affine asymptote.",
        ],
        "main_module": "src/typeb/transport/branch01_secondary_optimal_convergence.py",
        "independent_verifier": "测试/只读分支01第058轮二级最优解验证.py",
        "theorem": "文档/分支01/定理/横超射线值的二级最优解聚点与永不激活边界.md",
        "previous_round_witness": "见证/运输/branch01-actual-slope-intercept.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived cost identities, finite-line parameters, pair crossing times, dyadic phases, geometric tails and convergence certificates are constructed. Finite hypergraphs and finite extended-weight transversals are separately named audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.secondary-optimal-convergence.witness.v1", "schema")
    require(payload["round"] == 58
            and payload["claim_ids"] == ["B01-T157", "B01-T158"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 58, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "finite_ray_feasible_instance_count": payload["result"]["finite_cluster_audit"][
            "finite_ray_feasible_instance_count"],
        "late_optimal_transversal_check_count": payload["result"][
            "finite_cluster_audit"]["late_optimal_transversal_check_count"],
        "closed_form_certificate_count": payload["result"][
            "infinite_nonactivation_audit"]["closed_form_certificate_count"],
        "late_coordinate_certificate_count": payload["result"][
            "infinite_nonactivation_audit"]["late_coordinate_certificate_count"],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.verify + args.audit_json == 1, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
