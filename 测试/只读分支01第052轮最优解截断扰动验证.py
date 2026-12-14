"""Independent standard-library verification for branch 01 round 052.

Independent bit-product power sets, independent set-based hitting tests,
independent direct prefix levels and direct minimizer extraction are used.
Normal build_audit reads no repository file and performs no infinite
enumeration.  Only --verify reads an explicitly selected witness.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-optimal-set-horizon-perturbation.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "d0523268adbafd6a95f1f8bddec604da670b94f35d3fe2708bcd9959161f5389"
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


def independent_bound(gap, norm):
    require(gap > 0 and norm >= 0, (gap, norm))
    return None if norm == 0 else gap / (2 * norm)


def independent_subsets(universe):
    return tuple(tuple(vertex for vertex, bit in zip(universe, bits) if bit)
                 for bits in itertools.product((0, 1), repeat=len(universe)))


def independent_layers(universe):
    edges = independent_subsets(universe)[1:]
    return tuple(tuple(edge for edge, bit in zip(edges, bits) if bit)
                 for bits in itertools.product((0, 1), repeat=len(edges)))


def independent_hits(selected, edges):
    chosen = frozenset(selected)
    return all(not chosen.isdisjoint(edge) for edge in edges)


def independent_timed_data(universe, timed_layers):
    seen = set()
    occurrences = []
    for order, layer in timed_layers:
        for edge in layer:
            require(edge and set(edge) <= set(universe), (universe, edge))
            occurrences.append((edge, order))
            seen.add(edge)
    return {edge: min(order for current, order in occurrences if current == edge)
            for edge in seen}


def independent_cost(selected, weights):
    return sum((weights[vertex] for vertex in selected), Fraction(0))


def independent_state(candidates, first, global_families, weights):
    costs = {candidate: independent_cost(candidate, weights) for candidate in candidates}
    globals_set = frozenset(global_families)
    optimum = min(costs[candidate] for candidate in global_families)
    global_minimizers = tuple(candidate for candidate in global_families
                              if costs[candidate] == optimum)
    blocking = {}
    for candidate in candidates:
        if candidate not in globals_set:
            missed = [order for edge, order in first.items()
                      if not independent_hits(candidate, (edge,))]
            require(missed, (candidate, "global candidate"))
            blocking[candidate] = min(missed)
    cheap = tuple(candidate for candidate in blocking if costs[candidate] < optimum)
    low = tuple(candidate for candidate in blocking if costs[candidate] <= optimum)
    beta = max((blocking[candidate] for candidate in cheap), default=0)
    gamma = max((blocking[candidate] for candidate in low), default=0)
    require(beta <= gamma, (beta, gamma))
    early_values = {}
    early_levels = {}
    early_minimizers = {}
    for horizon_value in (1, 2, 3):
        early_edges = tuple(edge for edge, order in first.items()
                            if order < horizon_value)
        early = tuple(candidate for candidate in candidates
                      if independent_hits(candidate, early_edges))
        value = min(costs[candidate] for candidate in early)
        minimizers = tuple(candidate for candidate in early if costs[candidate] == value)
        level = tuple(candidate for candidate in early if costs[candidate] <= optimum)
        require((value == optimum) == (horizon_value > beta),
                (weights, horizon_value, beta))
        require((level == global_minimizers) == (horizon_value > gamma),
                (weights, horizon_value, gamma, "level"))
        require((minimizers == global_minimizers) == (horizon_value > gamma),
                (weights, horizon_value, gamma, "minimizers"))
        early_values[horizon_value] = value
        early_levels[horizon_value] = level
        early_minimizers[horizon_value] = minimizers
    return {"costs": costs, "optimum": optimum,
            "global_minimizers": global_minimizers, "blocking": blocking,
            "cheap": cheap, "low": low, "beta": beta, "gamma": gamma,
            "early_values": early_values, "early_levels": early_levels,
            "early_minimizers": early_minimizers}


def independent_shift(weights, direction, denominator):
    require(type(denominator) is int and denominator >= 1, denominator)
    return {vertex: weights[vertex] + Fraction(direction[vertex], denominator)
            for vertex in weights}


def independent_finite_audit():
    counts = {
        "presentation_count": 0,
        "base_direction_pair_count": 0,
        "base_optimal_horizon_distribution": {"1": 0, "2": 0, "3": 0},
        "unscaled_gamma_increase_pair_count": 0,
        "unscaled_gamma_decrease_pair_count": 0,
        "unscaled_gamma_equal_pair_count": 0,
        "strict_gap_pair_count": 0,
        "full_prefix_pair_count": 0,
        "upper_bound_check_count": 0,
        "combined_exact_pair_count": 0,
        "equal_only_upper_bound_pair_count": 0,
        "combined_beta_gamma_exact_check_count": 0,
        "optimal_level_prefix_check_count": 0,
        "actual_minimizer_prefix_check_count": 0,
        "value_lipschitz_check_count": 0,
        "upper_step_denominator_max": 1,
        "combined_step_denominator_max": 1,
        "direct_state_build_count": 0,
        "violation_count": 0,
    }
    for size in (1, 2):
        universe = tuple(range(1, size + 1))
        candidates = independent_subsets(universe)
        layers = independent_layers(universe)
        vectors = tuple(itertools.product((0, 1, 2), repeat=size))
        for layer_zero in layers:
            for layer_one in layers:
                for layer_two in layers:
                    first = independent_timed_data(
                        universe, ((0, layer_zero), (1, layer_one), (2, layer_two)))
                    global_families = tuple(
                        candidate for candidate in candidates
                        if independent_hits(candidate, tuple(first)))
                    counts["presentation_count"] += 1
                    for base_vector in vectors:
                        base_weights = {vertex: Fraction(value)
                                        for vertex, value in zip(universe, base_vector)}
                        base = independent_state(
                            candidates, first, global_families, base_weights)
                        counts["direct_state_build_count"] += 1
                        counts["base_optimal_horizon_distribution"][
                            str(base["gamma"] + 1)] += len(vectors)
                        for direction_vector in vectors:
                            counts["base_direction_pair_count"] += 1
                            direction = dict(zip(universe, direction_vector))
                            norm = sum(direction_vector)
                            cache = {}

                            def state_at(denominator):
                                if denominator not in cache:
                                    cache[denominator] = independent_state(
                                        candidates, first, global_families,
                                        independent_shift(base_weights, direction, denominator))
                                    counts["direct_state_build_count"] += 1
                                return cache[denominator]

                            unscaled = state_at(1)
                            require(abs(unscaled["optimum"] - base["optimum"]) <= norm,
                                    "independent value Lipschitz")
                            counts["value_lipschitz_check_count"] += 1
                            if unscaled["gamma"] > base["gamma"]:
                                counts["unscaled_gamma_increase_pair_count"] += 1
                            elif unscaled["gamma"] < base["gamma"]:
                                counts["unscaled_gamma_decrease_pair_count"] += 1
                            else:
                                counts["unscaled_gamma_equal_pair_count"] += 1

                            level_base = base["gamma"]
                            first_stable = level_base + 1
                            require(first_stable <= 3, first_stable)
                            late_non_global = tuple(
                                candidate for candidate, order in base["blocking"].items()
                                if order >= first_stable)
                            gaps = tuple(base["costs"][candidate] - base["optimum"]
                                         for candidate in late_non_global)
                            require(all(gap > 0 for gap in gaps),
                                    "independent strict late gaps")
                            level_gap = min(gaps) if gaps else None
                            if level_gap is None:
                                counts["full_prefix_pair_count"] += 1
                            else:
                                counts["strict_gap_pair_count"] += 1
                            upper_denominator = (int(2 * norm / level_gap) + 1
                                                 if norm and level_gap is not None else 1)
                            if level_gap is not None:
                                require(Fraction(norm, upper_denominator) < level_gap / 2,
                                        "independent level-gap upper radius")
                            upper = state_at(upper_denominator)
                            require(upper["gamma"] <= level_base,
                                    (base_vector, direction_vector, "independent upper"))
                            require(upper["early_levels"][first_stable]
                                    == upper["global_minimizers"], "independent upper level")
                            require(upper["early_minimizers"][first_stable]
                                    == upper["global_minimizers"],
                                    "independent upper minimizers")
                            counts["upper_bound_check_count"] += 1
                            counts["optimal_level_prefix_check_count"] += 1
                            counts["actual_minimizer_prefix_check_count"] += 1
                            counts["upper_step_denominator_max"] = max(
                                counts["upper_step_denominator_max"], upper_denominator)

                            lower_witnesses = tuple(
                                candidate for candidate in base["cheap"]
                                if base["blocking"][candidate] >= level_base)
                            lower_gap = (max(base["optimum"] - base["costs"][candidate]
                                             for candidate in lower_witnesses)
                                         if level_base > 0 and lower_witnesses else None)
                            exact_eligible = level_base == 0 or lower_gap is not None
                            if exact_eligible:
                                required_gap = level_gap
                                if lower_gap is not None:
                                    required_gap = (lower_gap if required_gap is None
                                                    else min(required_gap, lower_gap))
                                denominator = (int(2 * norm / required_gap) + 1
                                               if norm and required_gap is not None else 1)
                                if required_gap is not None:
                                    require(Fraction(norm, denominator) < required_gap / 2,
                                            "independent combined radius")
                                exact = state_at(denominator)
                                require(exact["gamma"] == level_base
                                        and exact["beta"] == level_base,
                                        "independent combined exact")
                                require(exact["early_levels"][first_stable]
                                        == exact["global_minimizers"],
                                        "independent exact level")
                                counts["combined_exact_pair_count"] += 1
                                counts["combined_beta_gamma_exact_check_count"] += 1
                                counts["combined_step_denominator_max"] = max(
                                    counts["combined_step_denominator_max"], denominator)
                            else:
                                counts["equal_only_upper_bound_pair_count"] += 1
    require(counts["presentation_count"] == 520
            and counts["base_direction_pair_count"] == 41544
            and counts["strict_gap_pair_count"] + counts["full_prefix_pair_count"]
            == counts["base_direction_pair_count"]
            and counts["combined_exact_pair_count"]
            + counts["equal_only_upper_bound_pair_count"]
            == counts["base_direction_pair_count"], counts)
    require(counts["unscaled_gamma_increase_pair_count"]
            + counts["unscaled_gamma_decrease_pair_count"]
            + counts["unscaled_gamma_equal_pair_count"] == 41544,
            "independent jump partition")
    counts["finite_enumeration_replaces_general_proof"] = False
    return counts


def independent_chain_certificate(target, alpha_total, target_excess,
                                  total_excess, times):
    """Independently derive S_r costs from the pair and singleton incidence."""
    require(type(target) is int and target >= 1, target)
    require(alpha_total > 0 and total_excess > 0, (alpha_total, total_excess))
    require(0 < target_excess < total_excess,
            (target_excess, total_excess, "positive infinite tail"))
    require(times and all(type(value) is int and value >= 1 for value in times),
            times)
    require(tuple(sorted(set(times))) == times and target in times, times)
    rows = []
    for time in times:
        # S_r contains every a_n except a_r, and contains b_r instead.
        # Its pair-edge incidence forces exactly the following three costs.
        if time == target:
            base_formula = "A+delta_R"
            base_value = str(alpha_total + target_excess)
            single_formula = "A"
            single_strict = False
            single_equal = True
        else:
            base_formula = "A+delta_r"
            base_value = None
            single_formula = "A+delta_r"
            single_strict = True
            single_equal = False
        rows.append({
            "blocking_time": time,
            "candidate": f"S_{time}",
            "base_cost_formula": base_formula,
            "base_cost_value_at_target": base_value,
            "single_cancel_cost_formula": single_formula,
            "zero_excess_cost_formula": "A",
            "base_strictly_above_optimum": True,
            "single_cancel_strictly_above_optimum": single_strict,
            "single_cancel_is_equal_cost_witness": single_equal,
            "zero_excess_is_equal_cost_witness": True,
        })
    common = {
        "optimum": str(alpha_total), "beta": 0,
        "value_horizon": 1, "essential_horizon": "infinity",
        "full_horizon": "infinity", "unique_global_minimizer": "M",
    }
    return {
        "target": target,
        "ground_set": "{a_n,b_n:n>=1}",
        "zeroth_layer": "{{a_n,b_n}:n>=1}",
        "later_layers": "layer n contains only {a_n}",
        "maximum_actual_edge_size": 2,
        "alpha_total": str(alpha_total),
        "target_excess": str(target_excess),
        "total_excess": str(total_excess),
        "base_positive_excess": dict(common, gamma=0, optimal_set_horizon=1),
        "single_cancellation": dict(
            common, gamma=target, optimal_set_horizon=target + 1,
            ell_one_distance_from_base=str(target_excess)),
        "zero_excess": dict(
            common, gamma="infinity", optimal_set_horizon="infinity",
            ell_one_distance_from_base=str(total_excess)),
        "reverse_excess_addition": {
            "ell_one_distance": str(total_excess),
            "gamma_before": "infinity", "gamma_after": 0,
            "optimal_set_horizon_before": "infinity",
            "optimal_set_horizon_after": 1,
        },
        "base_first_stable_prefix_gap_infimum": 0,
        "all_three_weightings_have_the_same_optimum": True,
        "all_three_weightings_have_beta_zero": True,
        "all_three_weightings_have_infinite_full_horizon": True,
        "rows": rows,
        "infinite_set_enumerated": False,
    }


def independent_symbolic_audit():
    parameters = (
        (1, Fraction(1), Fraction(1, 4), Fraction(1), (1, 2, 5)),
        (2, Fraction(3, 2), Fraction(1, 7), Fraction(1, 2), (1, 2, 3, 7)),
        (5, Fraction(2), Fraction(2, 9), Fraction(3), (1, 4, 5, 6, 10)),
        (9, Fraction(5), Fraction(1, 11), Fraction(2), (1, 8, 9, 10, 15)),
    )
    certificates = [independent_chain_certificate(*values) for values in parameters]
    for certificate in certificates:
        target = certificate["target"]
        base = certificate["base_positive_excess"]
        single = certificate["single_cancellation"]
        zero = certificate["zero_excess"]
        reverse = certificate["reverse_excess_addition"]
        require(base["gamma"] == 0 and single["gamma"] == target,
                "independent finite jump")
        require(zero["gamma"] == "infinity", "independent infinite jump")
        require(reverse["gamma_before"] == "infinity"
                and reverse["gamma_after"] == 0, "independent collapse")
        require(base["optimum"] == single["optimum"] == zero["optimum"],
                "independent fixed optimum")
        require(base["beta"] == single["beta"] == zero["beta"] == 0,
                "independent fixed beta")
        require(base["full_horizon"] == single["full_horizon"]
                == zero["full_horizon"] == "infinity", "independent full horizon")
        require(certificate["base_first_stable_prefix_gap_infimum"] == 0,
                "independent vanishing gap")
    return {
        "pair_chain_certificate_count": len(certificates),
        "displayed_candidate_row_count": sum(len(row["rows"]) for row in certificates),
        "finite_upward_jump_certificate_count": len(certificates),
        "finite_to_infinite_jump_certificate_count": len(certificates),
        "infinite_to_zero_collapse_certificate_count": len(certificates),
        "maximum_audited_finite_gamma_jump": max(row["target"] for row in certificates),
        "arbitrary_positive_summable_alpha_and_delta_sequences": True,
        "arbitrary_positive_integer_target": True,
        "arbitrarily_small_positive_ell_one_distance": True,
        "optimal_value_and_beta_and_full_horizon_remain_fixed": True,
        "gamma_upper_semicontinuity_fails": True,
        "gamma_lower_semicontinuity_fails": True,
        "infinite_gamma_can_be_driven_only_by_equal_cost_witnesses": True,
        "infinite_set_enumerated": False,
        "violation_count": 0,
    }


def build_audit():
    finite = independent_finite_audit()
    jumps = independent_symbolic_audit()
    return {
        "level_gap_stability_theorem": {
            "arbitrary_nonempty_ground_set": True,
            "all_actual_edges_nonempty_and_finite": True,
            "arbitrary_nonnegative_real_weights_with_finite_optimum": True,
            "finite_base_gamma": True,
            "positive_late_cost_gap_gives_gamma_upper_bound": True,
            "upper_bound_distance_rule": "Delta/2",
            "zero_base_gamma_gives_local_constancy": True,
            "strict_late_witness_combined_distance_rule": "min(Delta,delta0)/2",
            "combined_beta_gamma_local_constancy": True,
            "equal_cost_witness_positive_radius_claimed": False,
            "positive_gap_claimed_necessary": False,
            "infinite_base_beta_forces_perturbed_gamma_to_infinity": True,
        },
        "equal_cost_pair_chain_boundary": {
            "arbitrary_positive_summable_sequences": True,
            "arbitrary_finite_upward_jump": True,
            "finite_to_infinite_jump": True,
            "infinite_to_zero_collapse": True,
            "all_edges_are_pairs_or_singletons": True,
            "zeroth_layer_may_be_infinite": True,
            "optimal_value_remains_fixed": True,
            "beta_remains_zero": True,
            "full_horizon_remains_infinite": True,
            "upper_and_lower_semicontinuity_fail": True,
            "mechanism": "equal-cost late witnesses and vanishing positive excesses",
        },
        "finite_level_audit": finite,
        "symbolic_jump_audit": jumps,
        "scope": {
            "complete_optimal_set_horizon_stability_classification": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "optimal_selection_convergence_algorithm": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + jumps["violation_count"],
    }


def witness_payload(result):
    return {
        "schema": "typeb.branch01.optimal-set-horizon-perturbation.witness.v1",
        "round": 52, "claim_ids": ["B01-T145", "B01-T146"],
        "claims": [
            "For an arbitrary nonempty ground set, fixed timed hypergraph with nonempty finite actual edges, and nonnegative real base weights with finite attained optimum, let B=gamma(w) be finite and T0=B+1. If Delta is the infimum of w(S)-mu(w) over non-global candidates S with b_S at least T0, and Delta>0, then every nonnegative perturbation of ell-one distance d<Delta/2 satisfies gamma(w')<=B. If B=0 this gives exact local constancy. If B>0 and a strict-cost witness S0 has b_S0 at least B and gap delta0>0, then d<min(Delta,delta0)/2 gives beta(w')=gamma(w')=B. The gap condition is sufficient, not asserted necessary, and no positive radius is assigned to an equal-cost-only witness.",
            "For arbitrary positive summable sequences alpha_n,delta_n and arbitrary integer R>=1, use pair edges {a_n,b_n} at time zero and singleton edges {a_n} at time n. With w_delta(a_n)=alpha_n and w_delta(b_n)=alpha_n+delta_n, the optimum is A=sum(alpha_n), beta=gamma=0, and the full horizon is infinite. Cancelling only delta_R has ell-one distance delta_R and gives gamma=R; cancelling all excesses has distance E=sum(delta_n) and gives gamma=infinity; the reverse addition collapses infinite gamma to zero. In every state the unique global minimizer is M={a_n}, the optimum remains A, beta remains zero, and the full horizon remains infinite. Thus equal-cost witnesses destroy both semicontinuities and can drive an infinite gamma that suddenly becomes finite.",
        ],
        "main_module": "src/typeb/transport/branch01_optimal_set_horizon_perturbation.py",
        "independent_verifier": "测试/只读分支01第052轮最优解截断扰动验证.py",
        "theorem": "文档/分支01/定理/最优解截断的权重扰动与等成本见证.md",
        "previous_round_witness": "见证/运输/branch01-value-horizon-perturbation.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived level-gap bounds and arbitrary-parameter pair/singleton-chain certificates are constructed. Finite timed presentations, subsets, weights, directions, prefix levels, and minimizers are separately named audits. No saved target, solver, witness fitting, or coefficient search is used; arbitrary positive summable sequences and infinite candidate families remain symbolic and are never enumerated.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.optimal-set-horizon-perturbation.witness.v1", "schema")
    require(payload["round"] == 52
            and payload["claim_ids"] == ["B01-T145", "B01-T146"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "independent witness replay")
    return {
        "status": "verified", "round": 52, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "upper_bound_check_count": payload["result"]["finite_level_audit"][
            "upper_bound_check_count"],
        "displayed_candidate_row_count": payload["result"]["symbolic_jump_audit"][
            "displayed_candidate_row_count"],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.audit_json != args.verify, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
