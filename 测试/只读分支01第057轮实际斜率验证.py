"""Independent standard-library replay for branch 01 round 057.

Independent combination-based enumeration, direct subset costs, left/right product
and independent closed-form recurrences are used.  The ordinary audit reads no
repository file.  Only --verify reads the witness.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-actual-slope-intercept.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "520fb83f09c585c082a926b112bddad389fa0f7ad751997ea689b15f6db0de3b"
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
    global_slope = None
    for _, _, direction in rows:
        if direction is not None:
            global_slope = direction if global_slope is None else min(global_slope, direction)
    global_intercept = independent_min(
        base for _, base, direction in rows if direction == global_slope)
    actual_slope = None
    for _, base, direction in rows:
        if base is not None and direction is not None:
            actual_slope = direction if actual_slope is None else min(actual_slope, direction)
    secondary = independent_min(
        base for _, base, direction in rows
        if base is not None and direction == actual_slope)
    require(secondary is not None, "finite target secondary attainment")
    horizon = Fraction(0)
    for _, base, direction in rows:
        if base is None or direction is None:
            continue
        if direction > actual_slope:
            ratio = (secondary - base) / (direction - actual_slope)
            horizon = max(horizon, Fraction(0), ratio)
        else:
            require(direction == actual_slope and base >= secondary,
                    "actual parameter minima")
    return global_slope, global_intercept, actual_slope, secondary, horizon


def independent_active(rows, time):
    value = independent_value(rows, time)
    return tuple(sorted({(base, direction) for _, base, direction in rows
                         if base is not None and direction is not None
                         and independent_line(base, direction, time) == value}))


def finite_extended_audit():
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "empty_hypergraph_count": 0,
        "extended_weighted_instance_count": 0,
        "finite_ray_feasible_instance_count": 0,
        "infeasible_instance_count": 0,
        "feasible_transversal_total": 0,
        "global_direction_optimal_transversal_total": 0,
        "actual_slope_optimal_transversal_total": 0,
        "infinite_global_intercept_instance_count": 0,
        "strict_slope_gap_instance_count": 0,
        "positive_actual_slope_instance_count": 0,
        "positive_secondary_intercept_instance_count": 0,
        "finite_value_check_count": 0,
        "secondary_defect_bound_check_count": 0,
        "secondary_defect_order_check_count": 0,
        "global_defect_identity_check_count": 0,
        "ratio_lower_bound_check_count": 0,
        "ratio_order_check_count": 0,
        "late_actual_line_check_count": 0,
        "late_active_set_check_count": 0,
        "parameter_relation_check_count": 0,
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
            weight_pairs = itertools.product((Fraction(0), Fraction(1), None), repeat=size)
            for base in weight_pairs:
                directions = itertools.product((Fraction(0), Fraction(1), None), repeat=size)
                for direction in directions:
                    counts["extended_weighted_instance_count"] += 1
                    rows = independent_rows(transversals, base, direction)
                    if not any(b is not None and d is not None for _, b, d in rows):
                        counts["infeasible_instance_count"] += 1
                        continue
                    counts["finite_ray_feasible_instance_count"] += 1
                    counts["feasible_transversal_total"] += len(rows)
                    lam, beta, eta, gamma, horizon = independent_parameters(rows)
                    counts["global_direction_optimal_transversal_total"] += sum(
                        d == lam for _, _, d in rows)
                    counts["actual_slope_optimal_transversal_total"] += sum(
                        b is not None and d == eta for _, b, d in rows)
                    counts["infinite_global_intercept_instance_count"] += beta is None
                    counts["strict_slope_gap_instance_count"] += eta > lam
                    counts["positive_actual_slope_instance_count"] += eta > 0
                    counts["positive_secondary_intercept_instance_count"] += gamma > 0
                    require((beta is None) == (eta > lam), "finite strict-gap relation")
                    if eta == lam:
                        require(gamma == beta, "gamma=beta when eta=lambda")
                    else:
                        require(beta is None, "strict gap infinite beta")
                    counts["parameter_relation_check_count"] += 1
                    times = sorted({Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2),
                                    horizon, horizon + 1})
                    values = [independent_value(rows, time) for time in times]
                    defects = [value - eta * time for value, time in zip(values, times)]
                    for value, time, defect in zip(values, times, defects):
                        direct = independent_min(independent_line(b, d, time)
                                                 for _, b, d in rows)
                        require(value == direct, "direct extended value")
                        require(0 <= defect <= gamma, "secondary defect band")
                        require(value - lam * time == defect + (eta - lam) * time,
                                "global/secondary defect identity")
                        counts["finite_value_check_count"] += 1
                        counts["secondary_defect_bound_check_count"] += 1
                        counts["global_defect_identity_check_count"] += 1
                    for first, second in zip(defects, defects[1:]):
                        require(first <= second, "secondary defect order")
                        counts["secondary_defect_order_check_count"] += 1
                    positive = [(time, value) for time, value in zip(times, values)
                                if time > 0]
                    for time, value in positive:
                        require(value >= eta * time, "ratio lower bound")
                        counts["ratio_lower_bound_check_count"] += 1
                    for (t1, v1), (t2, v2) in zip(positive, positive[1:]):
                        # Cross multiplication avoids relying on a division implementation.
                        require(v1 * t2 >= v2 * t1, "decreasing secants")
                        counts["ratio_order_check_count"] += 1
                    for time in (horizon + 1, horizon + 2):
                        require(independent_value(rows, time) == gamma + eta * time,
                                "late actual line")
                        counts["late_actual_line_check_count"] += 1
                    pairs = independent_active(rows, horizon + 1)
                    require(pairs and all(pair == (gamma, eta) for pair in pairs),
                            "late active actual pair")
                    counts["late_active_set_check_count"] += 1
    counts.update({
        "universe_sizes": [1, 2, 3],
        "weight_alphabet": [0, 1, "infinity"],
        "late_horizon_rule": "positive-time crossing bound; check horizon+1 and horizon+2",
        "finite_eta_attainment_not_exported_to_infinite_models": True,
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def closed_form_prefix(horizon, time):
    """Independent closed form: repeatedly halve the next unsaturated line."""
    require(type(horizon) is int and horizon >= 0 and time >= 0, (horizon, time))
    term = (1 + Fraction(time)) / 2
    total = Fraction(0)
    for _ in range(horizon):
        total += Fraction(1) if term >= 1 else term
        term /= 2
    return total


def product_prefix(horizon, time):
    """Direct left/right product over all binary choices on the finite prefix."""
    totals = []
    for choices in itertools.product((False, True), repeat=horizon):
        total = Fraction(0)
        for index, left in enumerate(choices):
            left_cost = (1 + Fraction(time)) * Fraction(1, 2 ** (index + 1))
            total += left_cost if left else Fraction(1)
        totals.append(total)
    return min(totals)


def independent_band(base, gap, horizon, time):
    base = Fraction(base)
    gap = Fraction(gap)
    time = Fraction(time)
    require(base >= 0 and gap > 0 and type(horizon) is int and horizon >= 1
            and time >= 0, (base, gap, horizon, time))
    lower = base + gap * time + closed_form_prefix(horizon, time)
    width = (1 + time) * Fraction(1, 2 ** horizon)
    return lower, lower + width, width


def independent_star(base, gap):
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0, (base, gap))
    for time in map(Fraction, (0, "1/3", 1, 2, 7)):
        center = base + gap * time
        leaf_option = None  # infinitely many unit base-cost leaves
        require(independent_min((center, leaf_option)) == center,
                "center versus all leaves")
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "global_direction_optimum": "0",
        "global_intercept": "infinity",
        "actual_slope": str(gap), "secondary_intercept": str(base),
        "ray_value_rule": "a+c*t",
        "global_defect_rule": "a+c*t",
        "secondary_defect_rule": "a",
        "unique_finite_cost_minimizer": "center_singleton",
        "global_direction_optimal_transversal": "all_leaves",
        "all_actual_edges_have_size_two": True,
        "direction_is_ell_one": True, "base_is_ell_one": False,
        "strict_slope_gap": True, "infinite_set_enumerated": False,
    }


def independent_saturation(base, gap, horizon):
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0 and type(horizon) is int and horizon >= 1,
            (base, gap, horizon))
    time = Fraction(2 ** horizon - 1)
    lower, upper, width = independent_band(base, gap, horizon, time)
    require(lower == base + gap * time + horizon
            and upper == lower + 1 and width == 1, "independent saturation")
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "horizon": horizon, "time": str(time),
        "value_lower_bound": str(lower), "value_upper_bound": str(upper),
        "secondary_defect_lower_bound": str(base + horizon),
        "band_width": str(width), "ratio_upper_bound": str(upper / time),
        "first_n_pair_terms_saturated": True,
    }


def independent_cutoff(base, gap, cutoff):
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0 and type(cutoff) is int and cutoff >= 0,
            (base, gap, cutoff))
    tail = Fraction(1, 2 ** cutoff)
    # Independent geometric certificate: six dyadic blocks plus their residual.
    geometric = sum((tail * Fraction(1, 2 ** index) for index in range(1, 7)), Fraction(0))
    geometric += tail * Fraction(1, 2 ** 6)
    require(geometric == tail, "independent geometric tail")
    total_base = base + cutoff + tail
    total_direction = gap + tail
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "cutoff": cutoff, "base_cost": str(total_base),
        "direction_cost": str(total_direction),
        "base_cost_finite": True,
        "direction_excess_over_actual_slope": str(tail),
        "direction_excess_positive": tail > 0,
        "direction_excess_tends_to_zero_symbolically": True,
        "exact_actual_slope_with_finite_base_attained": False,
        "infinite_set_enumerated": False,
    }


def infinite_strict_gap_audit():
    parameters = ((0, 1), (2, 3), (Fraction(1, 2), Fraction(5, 7)),
                  (4, Fraction(1, 3)), (0, Fraction(7, 2)))
    stars = [independent_star(*pair) for pair in parameters]
    direct_checks = 0
    for horizon in range(6):
        for time in map(Fraction, (0, "1/2", 1, 3, 7)):
            require(closed_form_prefix(horizon, time) == product_prefix(horizon, time),
                    (horizon, time, "independent prefix product"))
            direct_checks += 1
    combined_parameters = ((0, 1), (2, Fraction(3, 2)),
                           (Fraction(1, 2), Fraction(5, 7)))
    band_checks = 0
    for base, gap in combined_parameters:
        for horizon in range(1, 6):
            for time in map(Fraction, (0, 2, 15)):
                lower, upper, width = independent_band(base, gap, horizon, time)
                require(lower <= upper and upper - lower == width
                        and width == (1 + time) * Fraction(1, 2 ** horizon),
                        "independent combined tail")
                band_checks += 1
    saturation = [independent_saturation(0, 1, horizon) for horizon in range(1, 9)]
    cutoffs = [independent_cutoff(base, gap, cutoff)
               for base, gap in combined_parameters
               for cutoff in (0, 1, 2, 5, 12)]
    require(all(Fraction(row["secondary_defect_lower_bound"]) == row["horizon"]
                for row in saturation), "secondary divergence")
    require(all(Fraction(row["direction_excess_over_actual_slope"]) > 0
                for row in cutoffs), "strict cutoff excess")
    return {
        "shared_center_certificate_count": len(stars),
        "shared_center_certificates": stars,
        "combined_model_value_rule": "a+c*t+D(t)",
        "combined_global_direction_optimum": "0",
        "combined_global_intercept": "infinity",
        "combined_actual_slope": "c",
        "combined_secondary_intercept": "infinity",
        "combined_secondary_defect_rule": "a+D(t)",
        "combined_direction_is_ell_one": True,
        "combined_base_is_ell_one": False,
        "prefix_direct_check_count": direct_checks,
        "combined_value_band_check_count": band_checks,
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
    finite = finite_extended_audit()
    infinite = infinite_strict_gap_audit()
    return {
        "actual_slope_and_secondary_intercept": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "actual_slope_equals_finite_base_direction_infimum": True,
            "secondary_defect_nonnegative_and_nondecreasing": True,
            "secondary_defect_limit_equals_finite_base_eta_optimal_base_infimum": True,
            "secondary_intercept_attained_when_finite": True,
            "finite_secondary_intercept_gives_exact_affine_asymptote": True,
            "infinite_secondary_intercept_is_sublinear": True,
            "one_sided_derivatives_converge_to_actual_slope": True,
            "eta_equals_lambda_implies_gamma_equals_beta": True,
            "strict_slope_gap_implies_infinite_global_intercept": True,
            "round056_formula_included_as_special_case": True,
            "finite_essential_basis_required": False,
            "finite_time_asymptote_activation_claimed_in_general": False,
        },
        "strict_slope_gap_boundaries": {
            "all_actual_edges_have_size_two": True,
            "strict_gap_with_arbitrary_finite_secondary_intercept": True,
            "strict_gap_with_infinite_secondary_intercept": True,
            "global_direction_optimum_zero": True,
            "actual_slope_arbitrary_positive_c": True,
            "finite_secondary_intercept_arbitrary_nonnegative_a": True,
            "direction_is_ell_one": True,
            "base_is_ell_one": False,
            "every_finite_time_value_finite_and_attained": True,
            "finite_affine_asymptote_at_global_direction_slope_exists": False,
        },
        "finite_extended_audit": finite,
        "infinite_strict_gap_audit": infinite,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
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
        "schema": "typeb.branch01.actual-slope-intercept.witness.v1",
        "round": 57, "claim_ids": ["B01-T155", "B01-T156"],
        "claims": [
            "On an arbitrary nonempty ground set with finite actual edges and extended nonnegative costs, assume one transversal has both finite base and direction costs. Let eta be the infimum of direction costs over transversals with finite base cost, and let gamma be the infimum of base costs over those finite-base transversals having direction cost exactly eta, allowing infinity. The actual slope L=lim F(t)/t equals eta and both one-sided derivatives tend to eta. H(t)=F(t)-eta*t is nonnegative, nondecreasing and has exact extended limit gamma. The proof uses a bounded compact subnet and uses finite base cost at the cluster point to recover the reverse direction bound. Finite gamma gives the exact affine asymptote eta*t+gamma; infinite gamma still gives H(t)=o(t). Eta=lambda implies gamma=beta in round 056, while eta>lambda forces beta=infinity.",
            "For arbitrary real a>=0 and c>0, binary edges {x,b_n} with w(x)=a, v(x)=c, w(b_n)=1 and v(b_n)=0 give lambda=0, beta=infinity, eta=c, gamma=a and F(t)=a+c*t. Adding a disjoint copy of round 056's divergent pair model gives F(t)=a+c*t+D(t), hence the same strict slope gap but gamma=infinity. Cutoff transversals have finite base a+K+2^(-K) and direction c+2^(-K), so they approach but cannot attain eta with finite base. Thus strict slope gaps are compatible with both finite and infinite secondary intercepts.",
        ],
        "main_module": "src/typeb/transport/branch01_actual_slope_intercept.py",
        "independent_verifier": "测试/只读分支01第057轮实际斜率验证.py",
        "theorem": "文档/分支01/定理/横超射线值的实际斜率与二级截距公式.md",
        "previous_round_witness": "见证/运输/branch01-asymptotic-transversal-line.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived extended-cost rules, finite-line parameters, shared-center classifications, pair formulas, prefix bands and geometric cutoff certificates are constructed. Finite hypergraphs and finite extended-weight transversals are separately named audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness():
    payload = json.loads(WITNESS.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.actual-slope-intercept.witness.v1",
            "schema")
    require(payload["round"] == 57 and payload["claim_ids"] == ["B01-T155", "B01-T156"],
            "ownership")
    require(payload["previous_round_witness_sha256"] == PREVIOUS_ROUND_WITNESS_SHA256,
            "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "independent witness replay")
    return {
        "status": "verified", "round": 57, "claim_ids": payload["claim_ids"],
        "witness": path_label(WITNESS), "result_sha256": canonical_sha256(payload["result"]),
        "finite_ray_feasible_instance_count": payload["result"]["finite_extended_audit"][
            "finite_ray_feasible_instance_count"],
        "strict_slope_gap_instance_count": payload["result"]["finite_extended_audit"][
            "strict_slope_gap_instance_count"],
        "saturation_certificate_count": payload["result"][
            "infinite_strict_gap_audit"]["saturation_certificate_count"],
        "cutoff_certificate_count": payload["result"][
            "infinite_strict_gap_audit"]["cutoff_certificate_count"],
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
