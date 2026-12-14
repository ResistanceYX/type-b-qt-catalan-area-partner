"""Independent standard-library verification for branch 01 round 053.

Independent bit-product power sets, inclusion-minimal edge extraction,
set-based hitting tests and direct early-minus-global calculations are used.
Normal build_audit reads no repository file.  Only --verify reads a witness.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-essential-gap-semicontinuity.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "d88e5c460a1f0fd4317e9d7d67e96f55e205f0d34472ba9f7caba2fd11a0d22f"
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


def independent_subsets(universe):
    return tuple(sorted(
        (tuple(vertex for vertex, bit in zip(universe, bits) if bit)
         for bits in itertools.product((0, 1), repeat=len(universe))),
        key=lambda edge: (len(edge), edge)))


def independent_layers(universe):
    edges = independent_subsets(universe)[1:]
    return tuple(tuple(edge for edge, bit in zip(edges, bits) if bit)
                 for bits in itertools.product((0, 1), repeat=len(edges)))


def independent_hits(selected, edges):
    chosen = frozenset(selected)
    return all(not chosen.isdisjoint(edge) for edge in edges)


def independent_timed_data(universe, timed_layers):
    allowed = frozenset(universe)
    occurrences = []
    for order, layer in timed_layers:
        require(type(order) is int and order >= 0, order)
        for edge in layer:
            require(edge and frozenset(edge) <= allowed, (universe, edge))
            occurrences.append((edge, order))
    first = {}
    for edge, order in occurrences:
        first[edge] = min(order, first.get(edge, order))
    essential = tuple(sorted(
        (edge for edge in first
         if not any(other != edge and frozenset(other) < frozenset(edge)
                    for other in first)),
        key=lambda edge: (len(edge), edge)))
    essential_first = {edge: first[edge] for edge in essential}
    tau = max(essential_first.values(), default=0)
    return essential, essential_first, first, tuple(occurrences), tau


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
    return {"costs": costs, "optimum": optimum,
            "global_minimizers": global_minimizers, "blocking": blocking,
            "cheap": cheap, "low": low, "beta": beta, "gamma": gamma}


def independent_finite_audit():
    counts = {
        "presentation_count": 0,
        "empty_essential_basis_presentation_count": 0,
        "finite_essential_basis_check_count": 0,
        "essential_global_equivalence_check_count": 0,
        "weighted_instance_count": 0,
        "early_late_identity_check_count": 0,
        "late_candidate_membership_check_count": 0,
        "late_gap_positivity_check_count": 0,
        "positive_gap_instance_count": 0,
        "empty_late_family_instance_count": 0,
        "late_gap_attainment_check_count": 0,
        "gamma_bounded_by_essential_horizon_check_count": 0,
        "minimum_nonempty_gap": None,
        "maximum_nonempty_gap": None,
        "optimal_horizon_distribution": {"1": 0, "2": 0, "3": 0},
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
                    timed = ((0, layer_zero), (1, layer_one), (2, layer_two))
                    essential, essential_first, first, normalized, tau = (
                        independent_timed_data(universe, timed))
                    require(len(essential) <= len(first)
                            and tau == max(essential_first.values(), default=0),
                            (universe, timed, essential, tau))
                    counts["presentation_count"] += 1
                    counts["empty_essential_basis_presentation_count"] += not essential
                    counts["finite_essential_basis_check_count"] += 1
                    global_families = []
                    for candidate in candidates:
                        from_all_edges = independent_hits(candidate, tuple(first))
                        from_essential = independent_hits(candidate, essential)
                        require(from_all_edges == from_essential,
                                (universe, timed, candidate, "essential identity"))
                        counts["essential_global_equivalence_check_count"] += 1
                        if from_all_edges:
                            global_families.append(candidate)
                    global_families = tuple(global_families)
                    global_set = frozenset(global_families)
                    for vector in vectors:
                        weights = {vertex: Fraction(value)
                                   for vertex, value in zip(universe, vector)}
                        state = independent_state(candidates, first, global_families, weights)
                        counts["weighted_instance_count"] += 1
                        counts["optimal_horizon_distribution"][
                            str(state["gamma"] + 1)] += 1
                        require(state["gamma"] <= tau,
                                (universe, timed, vector, "gamma bound"))
                        counts["gamma_bounded_by_essential_horizon_check_count"] += 1

                        first_stable = state["gamma"] + 1
                        early_edges = [edge for edge, order in first.items()
                                       if order < first_stable]
                        early = [candidate for candidate in candidates
                                 if independent_hits(candidate, early_edges)]
                        direct_late = tuple(candidate for candidate in early
                                            if candidate not in global_set)
                        late = tuple(candidate for candidate, order
                                     in state["blocking"].items()
                                     if order >= first_stable)
                        require(late == direct_late,
                                (universe, timed, vector, "late identity"))
                        counts["early_late_identity_check_count"] += 1
                        counts["late_candidate_membership_check_count"] += len(late)
                        gaps = tuple(state["costs"][candidate] - state["optimum"]
                                     for candidate in late)
                        require(all(gap > 0 for gap in gaps),
                                (universe, timed, vector, "late positivity"))
                        counts["late_gap_positivity_check_count"] += len(gaps)
                        if late:
                            minimum_cost = min(state["costs"][candidate]
                                               for candidate in late)
                            attainers = [candidate for candidate in late
                                         if state["costs"][candidate] == minimum_cost]
                            require(attainers, "no finite gap attainer")
                            gap = minimum_cost - state["optimum"]
                            counts["late_gap_attainment_check_count"] += 1
                            counts["positive_gap_instance_count"] += 1
                            old_min = counts["minimum_nonempty_gap"]
                            old_max = counts["maximum_nonempty_gap"]
                            counts["minimum_nonempty_gap"] = (
                                gap if old_min is None else min(old_min, gap))
                            counts["maximum_nonempty_gap"] = (
                                gap if old_max is None else max(old_max, gap))
                        else:
                            counts["empty_late_family_instance_count"] += 1
    require(counts["presentation_count"] == 520
            and counts["weighted_instance_count"] == 4632
            and counts["empty_essential_basis_presentation_count"] == 2
            and counts["positive_gap_instance_count"]
            + counts["empty_late_family_instance_count"] == 4632, counts)
    for key in ("minimum_nonempty_gap", "maximum_nonempty_gap"):
        if counts[key] is not None:
            counts[key] = str(counts[key])
    counts["universe_sizes"] = [1, 2]
    counts["weights_audited"] = [0, 1, 2]
    counts["direction_space_rerun"] = False
    counts["finite_enumeration_replaces_general_proof"] = False
    return counts


def independent_drop_certificate(target, epsilon):
    """Independently recompute all four rows of the arbitrary-R model."""
    require(type(target) is int and target >= 1, target)
    epsilon = Fraction(epsilon)
    require(epsilon > 0, epsilon)
    universe = (1, 2)
    candidates = ((), (2,), (1,), (1, 2))
    timed = ((0, ((1, 2),)), (target, ((1,),)))
    essential, essential_first, first, normalized, tau = independent_timed_data(
        universe, timed)
    require(essential == ((1,),) and essential_first == {(1,): target}
            and tau == target, (target, essential, essential_first, tau))
    global_families = tuple(candidate for candidate in candidates
                            if independent_hits(candidate, tuple(first)))
    require(global_families == ((1,), (1, 2)), global_families)
    base = independent_state(candidates, first, global_families, {1: Fraction(0),
                                                                 2: Fraction(0)})
    perturbed = independent_state(candidates, first, global_families,
                                  {1: Fraction(0), 2: epsilon})
    require((base["optimum"], perturbed["optimum"]) == (0, 0), "independent optimum")
    require((base["beta"], perturbed["beta"]) == (0, 0), "independent beta")
    require(base["gamma"] == target and perturbed["gamma"] == 0,
            "independent gamma drop")
    require(base["blocking"] == {(): 0, (2,): target}
            and perturbed["blocking"] == base["blocking"], "independent blocking")
    require(base["low"] == ((), (2,)) and perturbed["low"] == ((),),
            "independent optimal-level rows")
    late = tuple(candidate for candidate, order in base["blocking"].items()
                 if order >= target + 1)
    require(not late, late)
    labels = {(): "empty", (2,): "{y}", (1,): "{x}", (1, 2): "{x,y}"}
    rows = []
    for candidate in candidates:
        rows.append({
            "candidate": labels[candidate],
            "subset": list(candidate),
            "is_global": candidate in global_families,
            "blocking_time": base["blocking"].get(candidate),
            "base_cost": str(base["costs"][candidate]),
            "perturbed_cost": str(perturbed["costs"][candidate]),
            "base_optimal_level_non_global": candidate in base["low"],
            "perturbed_optimal_level_non_global": candidate in perturbed["low"],
            "base_global_minimizer": candidate in base["global_minimizers"],
            "perturbed_global_minimizer": candidate in perturbed["global_minimizers"],
        })
    common = {
        "optimum": "0", "beta": 0, "value_horizon": 1,
        "essential_horizon": target, "full_horizon": target + 1,
    }
    return {
        "target": target,
        "epsilon": str(epsilon),
        "ground_set": "{x,y}",
        "zeroth_layer": "{{x,y}}",
        "later_layer": f"layer {target} contains only {{x}}",
        "essential_basis": "{{x}}",
        "essential_basis_cardinality": 1,
        "global_transversals": ["{x}", "{x,y}"],
        "ell_one_distance": str(epsilon),
        "base_zero_weights": dict(
            common, gamma=target, optimal_set_horizon=target + 1,
            global_minimizers=["{x}", "{x,y}"],
            first_stable_prefix=target + 1,
            late_candidate_family="empty", late_cost_gap="infinity"),
        "positive_y_perturbation": dict(
            common, gamma=0, optimal_set_horizon=1,
            global_minimizers=["{x}"]),
        "gamma_drop": target,
        "optimal_set_horizon_drop": target,
        "rows": rows,
        "arbitrary_positive_real_epsilon_proved_symbolically": True,
        "finite_model_searched_for_target": False,
    }


def independent_symbolic_audit():
    parameters = (
        (1, Fraction(1)),
        (2, Fraction(1, 7)),
        (5, Fraction(3, 2)),
        (9, Fraction(1, 11)),
    )
    certificates = [independent_drop_certificate(*values) for values in parameters]
    for certificate in certificates:
        target = certificate["target"]
        base = certificate["base_zero_weights"]
        perturbed = certificate["positive_y_perturbation"]
        require(base["gamma"] == target and perturbed["gamma"] == 0,
                "independent finite drop")
        require(base["optimal_set_horizon"] == target + 1
                and perturbed["optimal_set_horizon"] == 1,
                "independent horizon drop")
        require(base["optimum"] == perturbed["optimum"] == "0"
                and base["beta"] == perturbed["beta"] == 0
                and base["value_horizon"] == perturbed["value_horizon"] == 1
                and base["full_horizon"] == perturbed["full_horizon"] == target + 1,
                "independent fixed invariants")
        require(base["late_cost_gap"] == "infinity", "independent empty late family")
        require(Fraction(certificate["ell_one_distance"])
                == Fraction(certificate["epsilon"]) > 0, "independent distance")
    return {
        "two_point_certificate_count": len(certificates),
        "displayed_candidate_row_count": sum(len(row["rows"]) for row in certificates),
        "finite_downward_jump_certificate_count": len(certificates),
        "maximum_audited_gamma_drop": max(row["target"] for row in certificates),
        "arbitrary_positive_integer_target": True,
        "arbitrary_positive_real_epsilon": True,
        "arbitrarily_small_positive_ell_one_distance": True,
        "optimal_value_and_beta_and_value_horizon_remain_fixed": True,
        "full_horizon_remains_fixed": True,
        "gamma_lower_semicontinuity_fails": True,
        "infinite_gap_prevents_downward_jump_claimed": False,
        "violation_count": 0,
    }


def build_audit():
    finite = independent_finite_audit()
    drops = independent_symbolic_audit()
    return {
        "finite_essential_basis_theorem": {
            "arbitrary_nonempty_ground_set": True,
            "all_actual_edges_nonempty_and_finite": True,
            "finite_global_essential_basis": True,
            "arbitrary_nonnegative_real_weights_with_finite_optimum": True,
            "global_transversal_family_clopen": True,
            "late_family_is_compact": True,
            "nonempty_late_gap_is_attained_and_strictly_positive": True,
            "infinite_attained_gap_allowed": True,
            "empty_late_family_gap_convention": "infinity",
            "empty_essential_basis_convention": "tau=0 and every subset is global",
            "upper_neighborhood_distance_rule": "Delta/2",
            "gamma_upper_semicontinuous": True,
            "optimal_set_horizon_upper_semicontinuous": True,
            "zero_base_gamma_gives_local_constancy": True,
            "strict_late_witness_can_add_local_constancy": True,
            "lower_semicontinuity_claimed": False,
            "positive_gap_claimed_necessary": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs_claimed": False,
        },
        "two_point_downward_jump_boundary": {
            "arbitrary_finite_gamma_drop": True,
            "arbitrarily_small_ell_one_perturbation": True,
            "finite_essential_basis_cardinality": 1,
            "all_layers_and_edges_finite": True,
            "base_late_family_empty_and_gap_infinite": True,
            "optimal_value_remains_zero": True,
            "beta_and_value_horizon_remain_fixed": True,
            "full_horizon_remains_fixed": True,
            "lower_semicontinuity_fails": True,
        },
        "finite_essential_gap_audit": finite,
        "symbolic_downward_jump_audit": drops,
        "scope": {
            "complete_optimal_set_horizon_stability_classification": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "essential_kernel_preserves_all_first_blocking_times": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "optimal_selection_convergence_algorithm": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + drops["violation_count"],
    }


def witness_payload(result):
    return {
        "schema": "typeb.branch01.essential-gap-semicontinuity.witness.v1",
        "round": 53, "claim_ids": ["B01-T147", "B01-T148"],
        "claims": [
            "For an arbitrary nonempty ground set, a timed hypergraph whose actual edges are nonempty and finite, and a finite global essential basis, the global transversal family is clopen in the product space. For nonnegative real weights with finite optimum, gamma is finite and the non-global candidates in the first stable prefix form a compact late family. Its cost gap above the optimum is infinity when empty and otherwise is attained and strictly positive, with infinite attained gap allowed. Consequently every nonnegative perturbation of ell-one distance d<Delta/2 has gamma no larger and optimal-set horizon no larger than at the base; hence both are upper semicontinuous under ell-one convergence. Empty essential bases use tau=0 and the all-subsets convention. No lower semicontinuity, necessity of the gap, or uniform algorithm for arbitrary infinite inputs is claimed.",
            "For every integer R>=1 and real epsilon>0, use vertices x,y, the pair edge {x,y} at time zero and the singleton {x} at time R. The essential basis is the single edge {x}. With zero base weights and a perturbation assigning epsilon only to y, both optima and beta values are zero, the value horizon is one, and the full horizon is R+1 throughout. Nevertheless gamma drops from R to zero and the optimal-set horizon from R+1 to one, while the base first-stable-prefix late family is empty and its gap is infinite. Thus finite essential bases and even an infinite gap convention do not imply lower semicontinuity.",
        ],
        "main_module": "src/typeb/transport/branch01_essential_gap_semicontinuity.py",
        "independent_verifier": "测试/只读分支01第053轮有限本质基截断验证.py",
        "theorem": "文档/分支01/定理/有限本质基的最优解截断半连续性.md",
        "previous_round_witness": "见证/运输/branch01-optimal-set-horizon-perturbation.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived finite-essential-basis checks and arbitrary-parameter two-point certificates are constructed. Finite timed presentations, subsets and weights are separately named audits. No saved target, solver, witness fitting, coefficient search, or direction-space rerun is used; arbitrary ground sets and arbitrary real parameters remain covered by the general proofs.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.essential-gap-semicontinuity.witness.v1", "schema")
    require(payload["round"] == 53
            and payload["claim_ids"] == ["B01-T147", "B01-T148"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "independent witness replay")
    return {
        "status": "verified", "round": 53, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "weighted_instance_count": payload["result"]["finite_essential_gap_audit"][
            "weighted_instance_count"],
        "displayed_candidate_row_count": payload["result"][
            "symbolic_downward_jump_audit"]["displayed_candidate_row_count"],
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
