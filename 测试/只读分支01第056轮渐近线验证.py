"""Independent standard-library replay for branch 01 round 056.

Independent combination-based enumeration and direct per-subset costs are used.
The ordinary audit reads no repository file.  Only --verify reads the witness.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-asymptotic-transversal-line.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "d6949e4cbfef8ac7189a5319a053303460e54b7dbbdab97bc2c504fdce4d3758"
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


def independent_cost(selected, weights):
    total = 0
    for vertex in selected:
        total += weights[vertex]
    return total


def independent_hits(selected, edges):
    for edge in edges:
        if not any(vertex in selected for vertex in edge):
            return False
    return True


def independent_ray_value(transversals, base, direction, time):
    values = []
    for selected in transversals:
        values.append(Fraction(independent_cost(selected, base))
                      + time * independent_cost(selected, direction))
    require(values, "nonempty finite transversals")
    return min(values)


def independent_active_pairs(transversals, base, direction, time):
    optimum = independent_ray_value(transversals, base, direction, time)
    active = set()
    for selected in transversals:
        first = Fraction(independent_cost(selected, base))
        second = Fraction(independent_cost(selected, direction))
        if first + time * second == optimum:
            active.add((first, second))
    return tuple(sorted(active))


def independent_parameters(transversals, base, direction):
    slope = None
    for selected in transversals:
        value = independent_cost(selected, direction)
        slope = value if slope is None else min(slope, value)
    intercept = None
    direction_count = 0
    for selected in transversals:
        if independent_cost(selected, direction) == slope:
            direction_count += 1
            value = independent_cost(selected, base)
            intercept = value if intercept is None else min(intercept, value)
    intercept_count = 0
    for selected in transversals:
        if (independent_cost(selected, direction) == slope
                and independent_cost(selected, base) == intercept):
            intercept_count += 1
    return Fraction(slope), Fraction(intercept), direction_count, intercept_count


def finite_transversal_audit():
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "empty_hypergraph_count": 0,
        "weighted_instance_count": 0,
        "transversal_total": 0,
        "direction_optimal_transversal_total": 0,
        "intercept_optimal_transversal_total": 0,
        "multiple_direction_optimum_instance_count": 0,
        "multiple_intercept_optimum_instance_count": 0,
        "positive_direction_optimum_instance_count": 0,
        "positive_intercept_instance_count": 0,
        "finite_value_check_count": 0,
        "defect_bound_check_count": 0,
        "defect_order_check_count": 0,
        "ratio_lower_bound_check_count": 0,
        "ratio_order_check_count": 0,
        "asymptotic_value_check_count": 0,
        "asymptotic_active_set_check_count": 0,
        "asymptotic_derivative_check_count": 0,
        "violation_count": 0,
    }
    for size in (1, 2, 3):
        counts["universe_size_total"] += size
        subsets = independent_subsets(size)
        for edges in independent_hypergraphs(size):
            counts["hypergraph_count"] += 1
            counts["empty_hypergraph_count"] += len(edges) == 0
            transversals = tuple(selected for selected in subsets
                                 if independent_hits(selected, edges))
            counts["transversal_total"] += len(transversals) * (4 ** size)
            for base in itertools.product((0, 1), repeat=size):
                for direction in itertools.product((0, 1), repeat=size):
                    counts["weighted_instance_count"] += 1
                    slope, intercept, direction_count, intercept_count = \
                        independent_parameters(transversals, base, direction)
                    counts["direction_optimal_transversal_total"] += direction_count
                    counts["intercept_optimal_transversal_total"] += intercept_count
                    counts["multiple_direction_optimum_instance_count"] += direction_count > 1
                    counts["multiple_intercept_optimum_instance_count"] += intercept_count > 1
                    counts["positive_direction_optimum_instance_count"] += slope > 0
                    counts["positive_intercept_instance_count"] += intercept > 0
                    times = sorted({Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2),
                                    Fraction(size + 1), Fraction(size + 2)})
                    values = [independent_ray_value(transversals, base, direction, time)
                              for time in times]
                    defects = []
                    for time, value in zip(times, values):
                        direct = min(Fraction(independent_cost(selected, base))
                                     + time * independent_cost(selected, direction)
                                     for selected in transversals)
                        require(value == direct, "independent direct value")
                        defect = value - slope * time
                        defects.append(defect)
                        require(0 <= defect <= intercept, "independent defect bounds")
                        counts["finite_value_check_count"] += 1
                        counts["defect_bound_check_count"] += 1
                    for index in range(len(defects) - 1):
                        require(defects[index] <= defects[index + 1], "defect order")
                        counts["defect_order_check_count"] += 1
                    positive = [(time, value) for time, value in zip(times, values)
                                if time > 0]
                    for time, value in positive:
                        require(value >= slope * time, "ratio above direction optimum")
                        counts["ratio_lower_bound_check_count"] += 1
                    for index in range(len(positive) - 1):
                        first_time, first_value = positive[index]
                        second_time, second_value = positive[index + 1]
                        require(first_value * second_time >= second_value * first_time,
                                "ratio order cross multiplication")
                        counts["ratio_order_check_count"] += 1
                    for time in (Fraction(size + 1), Fraction(size + 2)):
                        value = independent_ray_value(transversals, base, direction, time)
                        require(value == intercept + slope * time, "late line")
                        pairs = independent_active_pairs(transversals, base, direction, time)
                        require(pairs, "late active nonempty")
                        for pair in pairs:
                            require(pair == (intercept, slope), "late active costs")
                        require(min(pair[1] for pair in pairs) == slope
                                and max(pair[1] for pair in pairs) == slope,
                                "late derivatives")
                        counts["asymptotic_value_check_count"] += 1
                        counts["asymptotic_active_set_check_count"] += 1
                        counts["asymptotic_derivative_check_count"] += 1
    counts.update({
        "universe_sizes": [1, 2, 3],
        "weight_alphabet": [0, 1],
        "late_horizon_rule": "n+1 and n+2 for integer binary finite targets",
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def independent_line_value(intercepts, slopes, time):
    values = [Fraction(base) + time * Fraction(slope)
              for base, slope in zip(intercepts, slopes)]
    require(values and time >= 0, "finite line family")
    return min(values)


def single_edge_asymptotic_certificate(intercepts, slopes):
    intercepts = tuple(Fraction(value) for value in intercepts)
    slopes = tuple(Fraction(value) for value in slopes)
    require(intercepts and len(intercepts) == len(slopes), "line lengths")
    for value in intercepts + slopes:
        require(value >= 0, "line sign")
    slope = min(slopes)
    witness = None
    for index, direction in enumerate(slopes):
        if direction == slope and (witness is None
                                   or intercepts[index] < intercepts[witness]):
            witness = index
    intercept = intercepts[witness]
    horizon = Fraction(0)
    for base, direction in zip(intercepts, slopes):
        if direction == slope:
            require(base >= intercept, "minimum intercept")
        else:
            ratio = (intercept - base) / (direction - slope)
            if ratio > horizon:
                horizon = ratio
    for time in (horizon, horizon + 1):
        require(independent_line_value(intercepts, slopes, time)
                == intercept + slope * time, "independent late line")
    return {
        "intercepts": [str(value) for value in intercepts],
        "slopes": [str(value) for value in slopes],
        "direction_optimum": str(slope), "asymptotic_intercept": str(intercept),
        "witness_index": witness, "activation_horizon": str(horizon),
        "strict_horizon": str(horizon + 1),
        "exact_line_at_and_after_horizon": True,
    }


def geometric_pair_asymptotic_certificate(q, horizon):
    q = Fraction(q)
    require(q > 1 and type(horizon) is int and horizon >= 1, (q, horizon))
    base = q / (q - 1)
    quadratic = q * q / (q * q - 1)
    # Independent closed form for sum_{0<=n<N}q^(-n).
    phase_slope = (q - q ** (1 - horizon)) / (q - 1)
    phase_time = q ** (-horizon)
    value = base + quadratic * q ** (-2 * horizon) + phase_slope * phase_time
    intercept = base + quadratic
    gap = intercept - value
    require(gap > 0, "independent left-endpoint gap")
    return {
        "q": str(q), "phase_horizon": horizon,
        "direction_optimum": "0", "asymptotic_intercept": str(intercept),
        "phase_time": str(phase_time), "phase_value": str(value),
        "strict_gap_to_asymptote": str(gap),
        "phase_endpoint": "left",
        "unique_direction_optimal_transversal": "all_right",
        "eventual_asymptote_attained": True,
        "infinite_set_enumerated": False,
    }


def single_edge_and_pair_audit():
    families = (
        ((0, 1, 4), (3, 1, 0)),
        ((2, 0, 5), (1, 1, 1)),
        ((3, 1, 4, 0), (0, 2, 2, 2)),
        ((0,), (0,)),
        ((Fraction(1, 3), Fraction(5, 2), Fraction(7, 5)),
         (Fraction(3, 2), Fraction(1, 2), Fraction(1, 2))),
    )
    rows = [single_edge_asymptotic_certificate(*family) for family in families]
    geometric = [geometric_pair_asymptotic_certificate(q, horizon)
                 for q, horizon in ((Fraction(2), 1), (Fraction(2), 5),
                                    (Fraction(3, 2), 3), (Fraction(5), 4),
                                    (Fraction(4, 3), 6))]
    for row in geometric:
        require(Fraction(row["strict_gap_to_asymptote"]) > 0, "geometric gaps")
    return {
        "single_edge_certificate_count": len(rows),
        "single_edge_certificates": rows,
        "geometric_pair_certificate_count": len(geometric),
        "geometric_pair_certificates": geometric,
        "previous_round_claim_reproved_as_new": False,
        "previous_round_claim_used_only_as_application": True,
        "violation_count": 0,
    }


def divergent_left_cost(index, time):
    require(type(index) is int and index >= 0 and time >= 0, (index, time))
    return (1 + time) / (1 << (index + 1))


def divergent_prefix_value(horizon, time):
    require(type(horizon) is int and horizon >= 0 and time >= 0, (horizon, time))
    total = Fraction(0)
    for index in range(horizon):
        left = divergent_left_cost(index, time)
        total += left if left < 1 else Fraction(1)
    return total


def divergent_prefix_direct(horizon, time):
    require(type(horizon) is int and horizon >= 0 and time >= 0, (horizon, time))
    totals = []
    # Independent left/right product rather than a bitmask.
    for choices in itertools.product((False, True), repeat=horizon):
        total = Fraction(0)
        for index, choose_left in enumerate(choices):
            total += (divergent_left_cost(index, time) if choose_left else Fraction(1))
        totals.append(total)
    return min(totals)


def divergent_value_band(horizon, time):
    lower = divergent_prefix_value(horizon, time)
    width = (1 + time) / (1 << horizon)
    return lower, lower + width, width


def divergent_saturation_certificate(horizon):
    require(type(horizon) is int and horizon >= 1, horizon)
    time = Fraction((1 << horizon) - 1)
    lower, upper, width = divergent_value_band(horizon, time)
    require(lower == horizon and upper == horizon + 1 and width == 1,
            "independent saturation")
    ratio_bound = (horizon + 1) / time
    return {
        "horizon": horizon, "time": str(time),
        "value_lower_bound": str(lower), "value_upper_bound": str(upper),
        "band_width": str(width), "ratio_upper_bound": str(ratio_bound),
        "first_n_terms_saturated": True,
    }


def cutoff_transversal_certificate(cutoff):
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    first_tail_term = Fraction(1, 1 << (cutoff + 1))
    direction = 2 * first_tail_term
    base = cutoff + direction
    require(direction == Fraction(1, 1 << cutoff)
            and direction / 2 == first_tail_term, "independent geometric tail")
    return {
        "cutoff": cutoff, "base_cost": str(base), "direction_cost": str(direction),
        "base_cost_finite": True, "direction_cost_positive": direction > 0,
        "direction_cost_tends_to_zero_symbolically": True,
        "base_cost_diverges_symbolically": True,
        "infinite_set_enumerated": False,
    }


def symbolic_infinite_intercept_audit():
    direct_checks = 0
    for horizon in range(6):
        for time in map(Fraction, (0, "1/2", 1, 3, 7)):
            require(divergent_prefix_value(horizon, time)
                    == divergent_prefix_direct(horizon, time), "prefix product optimum")
            direct_checks += 1
    band_checks = 0
    for horizon in range(1, 11):
        for time in map(Fraction, (0, "1/2", 3, 15)):
            lower, upper, width = divergent_value_band(horizon, time)
            require(lower <= upper and upper - lower == width
                    and width * (1 << horizon) == 1 + time, "independent tail band")
            band_checks += 1
    saturation = [divergent_saturation_certificate(horizon)
                  for horizon in range(1, 9)]
    cutoffs = [cutoff_transversal_certificate(cutoff)
               for cutoff in (0, 1, 2, 5, 12)]
    for row in saturation:
        require(Fraction(row["value_lower_bound"]) == row["horizon"], "saturation lower")
    for row in cutoffs:
        require(Fraction(row["direction_cost"]) > 0, "cutoff positive direction")
    return {
        "pair_edge_rule": "w(a_n)=v(a_n)=2^(-n-1), w(b_n)=1, v(b_n)=0",
        "direction_is_ell_one": True, "base_is_ell_one": False,
        "finite_ray_feasible_by_all_left": True,
        "global_direction_optimum": "0",
        "unique_direction_optimal_transversal": "all_right",
        "direction_optimal_base_cost": "infinity",
        "asymptotic_intercept": "infinity",
        "actual_asymptotic_slope": "0",
        "value_diverges": True,
        "value_over_time_tends_to_zero": True,
        "one_sided_derivatives_tend_to_zero": True,
        "prefix_direct_check_count": direct_checks,
        "value_band_check_count": band_checks,
        "saturation_certificate_count": len(saturation),
        "maximum_saturation_horizon": max(row["horizon"] for row in saturation),
        "saturation_certificates": saturation,
        "cutoff_certificate_count": len(cutoffs),
        "cutoff_certificates": cutoffs,
        "infinite_sets_enumerated": False,
        "finite_prefixes_replace_general_proof": False,
        "violation_count": 0,
    }


def build_audit():
    finite = finite_transversal_audit()
    certificates = single_edge_and_pair_audit()
    divergent = symbolic_infinite_intercept_audit()
    return {
        "exact_asymptotic_defect": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "every_finite_time_optimum_attained": True,
            "global_direction_optimum_attained": True,
            "defect_nonnegative_and_nondecreasing": True,
            "defect_limit_equals_direction_optimal_base_infimum": True,
            "extended_infinite_intercept_covered": True,
            "finite_intercept_gives_exact_affine_asymptote": True,
            "infinite_intercept_forces_defect_to_diverge": True,
            "one_sided_derivatives_converge_to_actual_slope": True,
            "finite_intercept_implies_actual_slope_equals_global_direction_optimum": True,
            "ell_one_base_and_direction_imply_finite_intercept": True,
            "finite_essential_basis_required": False,
            "finite_time_asymptote_activation_claimed_in_general": False,
        },
        "infinite_intercept_boundary": {
            "all_actual_edges_have_size_two": True,
            "direction_is_ell_one": True,
            "base_is_ell_one": False,
            "every_finite_time_value_finite_and_attained": True,
            "actual_slope_equals_global_direction_optimum_zero": True,
            "unique_direction_optimum_has_infinite_base_cost": True,
            "value_diverges_despite_zero_asymptotic_slope": True,
            "finite_affine_asymptote_at_global_direction_slope_exists": False,
        },
        "finite_transversal_audit": finite,
        "single_edge_and_pair_audit": certificates,
        "symbolic_infinite_intercept_audit": divergent,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "arbitrary_concave_function_representation_classified": False,
            "complete_optimal_set_horizon_stability_classification": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": (finite["violation_count"]
                            + certificates["violation_count"]
                            + divergent["violation_count"]),
    }


def witness_payload(result):
    return {
        "schema": "typeb.branch01.asymptotic-transversal-line.witness.v1",
        "round": 56, "claim_ids": ["B01-T153", "B01-T154"],
        "claims": [
            "On an arbitrary nonempty ground set with finite actual edges and extended nonnegative costs, assume one transversal has both finite base and direction costs. Every finite-time optimum and the global direction optimum lambda are attained. Put beta equal to the infimum of base costs on direction-optimal transversals, allowing infinity. The defect G(t)=F(t)-lambda*t is nonnegative and nondecreasing, and its exact extended limit is beta: monotonicity follows by inserting a t-optimal transversal at an earlier time, while a compact subnet rules out a finite limit below beta, including when beta is infinite. If beta is finite then 0<=G(t)<=beta, G increases to beta, the affine line lambda*t+beta is the exact asymptote, and both one-sided derivatives tend to lambda. In general both derivatives tend to the actual slope L=lim F(t)/t>=lambda. Ell-one base and direction data imply finite beta without any finite essential basis.",
            "On disjoint pair edges set w(a_n)=v(a_n)=2^(-n-1), w(b_n)=1 and v(b_n)=0. The all-left transversal makes every finite-time value finite and attainable, v is ell-one but w is not, and F(t) is the sum of min((1+t)2^(-n-1),1). The unique direction-optimal transversal is all-right, so lambda=0 but beta=infinity. For every N, t>=2^N-1 gives F(t)>=N, while F(t)<=N+(1+t)2^(-N) gives F(t)/t tending to zero. Thus the actual and global direction slopes agree at zero yet the defect diverges and no finite intercept exists. Cutoff transversals have finite base cost K+2^(-K) and direction cost 2^(-K), explaining the nonattainment exactly.",
        ],
        "main_module": "src/typeb/transport/branch01_asymptotic_transversal_line.py",
        "independent_verifier": "测试/只读分支01第056轮渐近线验证.py",
        "theorem": "文档/分支01/定理/横超射线值的精确渐近线与无限截距边界.md",
        "previous_round_witness": "见证/运输/branch01-countable-kink-realization.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived finite-line horizons, pair formulas, prefix bands and geometric cutoff certificates are constructed. Finite hypergraphs and finite binary transversals are separately named audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.asymptotic-transversal-line.witness.v1", "schema")
    require(payload["round"] == 56
            and payload["claim_ids"] == ["B01-T153", "B01-T154"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 56, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "weighted_instance_count": payload["result"]["finite_transversal_audit"][
            "weighted_instance_count"],
        "saturation_certificate_count": payload["result"][
            "symbolic_infinite_intercept_audit"]["saturation_certificate_count"],
        "cutoff_certificate_count": payload["result"][
            "symbolic_infinite_intercept_audit"]["cutoff_certificate_count"],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    args = parser.parse_args()
    require(args.verify != args.audit_json, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
