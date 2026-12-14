"""Branch 01 round 053: finite essential bases and one-sided stability.

General compactness proofs are in the theorem document.  The two-point
arbitrary-parameter certificates are proof-derived.  All finite presentations,
subsets and weights are separately named audits.  No saved target, solver,
witness fitting, or coefficient search is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_finite_dual_certificate as dual
from . import branch01_layered_finite_edge_horizon as layered
from . import branch01_weighted_optimum_horizon as horizon

require = dual.require
VerificationError = dual.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-essential-gap-semicontinuity.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "d88e5c460a1f0fd4317e9d7d67e96f55e205f0d34472ba9f7caba2fd11a0d22f"
)
Subset = tuple[int, ...]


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


def direct_cost(selected: Subset, weights: dict[int, Fraction]) -> Fraction:
    return sum((weights[vertex] for vertex in selected), Fraction(0))


def finite_state(candidates, first, global_families, weights):
    """Finite target audit of costs, first blocking times, beta and gamma."""
    costs = {candidate: direct_cost(candidate, weights) for candidate in candidates}
    global_set = set(global_families)
    optimum = min(costs[candidate] for candidate in global_families)
    global_minimizers = tuple(candidate for candidate in global_families
                              if costs[candidate] == optimum)
    blocking = {candidate: horizon.first_blocking_time(candidate, first)
                for candidate in candidates if candidate not in global_set}
    cheap = tuple(candidate for candidate, order in blocking.items()
                  if costs[candidate] < optimum)
    low = tuple(candidate for candidate, order in blocking.items()
                if costs[candidate] <= optimum)
    beta = max((blocking[candidate] for candidate in cheap), default=0)
    gamma = max((blocking[candidate] for candidate in low), default=0)
    require(beta <= gamma, (beta, gamma))
    return {"costs": costs, "optimum": optimum,
            "global_minimizers": global_minimizers, "blocking": blocking,
            "cheap": cheap, "low": low, "beta": beta, "gamma": gamma}


def finite_essential_gap_audit() -> dict:
    """Audit all 520 presentations and 4632 weightings on |U|=1,2.

    The new targets are the essential-edge/global-hitting identity, the direct
    early-minus-global description of the late family, and automatic positivity
    or emptiness of its cost gap.  No direction-space rerun is used.
    """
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
        candidates = tuple(sorted(dual.mask_subsets(universe),
                                  key=lambda edge: (len(edge), edge)))
        layers = layered.layer_families_audit(universe)
        vectors = tuple(itertools.product(range(3), repeat=size))
        for zeroth in layers:
            for first_layer in layers:
                for second in layers:
                    raw = ((0, zeroth), (1, first_layer), (2, second))
                    essential, essential_first, first, normalized, tau = (
                        horizon.timed_data(universe, raw))
                    require(all(edge for edge in essential)
                            and len(essential) <= len(dual.mask_subsets(universe)),
                            (universe, raw, essential))
                    require(tau == max(essential_first.values(), default=0), tau)
                    counts["presentation_count"] += 1
                    counts["empty_essential_basis_presentation_count"] += not essential
                    counts["finite_essential_basis_check_count"] += 1
                    global_families = []
                    for candidate in candidates:
                        direct_global = dual.hits_every_edge(candidate, tuple(first))
                        essential_global = dual.hits_every_edge(candidate, essential)
                        require(direct_global == essential_global,
                                (universe, raw, candidate, "essential equivalence"))
                        counts["essential_global_equivalence_check_count"] += 1
                        if direct_global:
                            global_families.append(candidate)
                    global_families = tuple(global_families)
                    global_set = set(global_families)
                    for vector in vectors:
                        weights = {vertex: Fraction(value)
                                   for vertex, value in zip(universe, vector)}
                        state = finite_state(candidates, first, global_families, weights)
                        counts["weighted_instance_count"] += 1
                        counts["optimal_horizon_distribution"][
                            str(state["gamma"] + 1)] += 1
                        require(state["gamma"] <= tau,
                                (universe, raw, vector, "gamma beyond tau"))
                        counts["gamma_bounded_by_essential_horizon_check_count"] += 1

                        first_stable = state["gamma"] + 1
                        require(first_stable <= 3, first_stable)
                        early_edges = tuple(edge for edge, order in first.items()
                                            if order < first_stable)
                        early = tuple(candidate for candidate in candidates
                                      if dual.hits_every_edge(candidate, early_edges))
                        late = tuple(candidate for candidate, order
                                     in state["blocking"].items()
                                     if order >= first_stable)
                        require(late == tuple(candidate for candidate in early
                                              if candidate not in global_set),
                                (universe, raw, vector, "early minus global"))
                        counts["early_late_identity_check_count"] += 1
                        counts["late_candidate_membership_check_count"] += len(late)
                        gaps = tuple(state["costs"][candidate] - state["optimum"]
                                     for candidate in late)
                        require(all(gap > 0 for gap in gaps),
                                (universe, raw, vector, "nonpositive late gap"))
                        counts["late_gap_positivity_check_count"] += len(gaps)
                        if gaps:
                            gap = min(gaps)
                            attainer = min(late, key=lambda candidate: (
                                state["costs"][candidate], candidate))
                            require(state["costs"][attainer] - state["optimum"] == gap,
                                    (universe, raw, vector, "gap not attained"))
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


def finite_drop_certificate(target: int, epsilon: Fraction) -> dict:
    """Proof-derived two-point certificate for arbitrary R>=1 and epsilon>0."""
    require(type(target) is int and target >= 1, target)
    epsilon = Fraction(epsilon)
    require(epsilon > 0, epsilon)
    # Coordinates 1,2 are x,y.  The four rows are a complete finite model,
    # while R and epsilon remain arbitrary parameters, not searched targets.
    universe = (1, 2)
    candidates = ((), (2,), (1,), (1, 2))  # empty, {y}, {x}, {x,y}
    timed = ((0, ((1, 2),)), (target, ((1,),)))
    essential, essential_first, first, normalized, tau = horizon.timed_data(
        universe, timed)
    require(essential == ((1,),) and essential_first == {(1,): target}
            and tau == target, (target, essential, essential_first, tau))
    global_families = tuple(candidate for candidate in candidates
                            if dual.hits_every_edge(candidate, tuple(first)))
    require(global_families == ((1,), (1, 2)), global_families)
    zero = {1: Fraction(0), 2: Fraction(0)}
    perturbed_weights = {1: Fraction(0), 2: epsilon}
    base = finite_state(candidates, first, global_families, zero)
    perturbed = finite_state(candidates, first, global_families, perturbed_weights)
    require((base["optimum"], perturbed["optimum"]) == (0, 0), "zero optimum")
    require((base["beta"], perturbed["beta"]) == (0, 0), "zero beta")
    require(base["gamma"] == target and perturbed["gamma"] == 0,
            (target, base["gamma"], perturbed["gamma"]))
    require(base["blocking"] == {(): 0, (2,): target}
            and perturbed["blocking"] == base["blocking"], "blocking rows")
    require(base["low"] == ((), (2,)) and perturbed["low"] == ((),),
            (base["low"], perturbed["low"]))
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


def symbolic_downward_jump_audit() -> dict:
    """Replay proof-derived certificates at several exact parameter values."""
    parameters = (
        (1, Fraction(1)),
        (2, Fraction(1, 7)),
        (5, Fraction(3, 2)),
        (9, Fraction(1, 11)),
    )
    certificates = [finite_drop_certificate(*values) for values in parameters]
    for certificate in certificates:
        target = certificate["target"]
        base = certificate["base_zero_weights"]
        perturbed = certificate["positive_y_perturbation"]
        require(base["gamma"] == target and perturbed["gamma"] == 0,
                "finite downward jump")
        require(base["optimal_set_horizon"] == target + 1
                and perturbed["optimal_set_horizon"] == 1, "horizon drop")
        require(base["optimum"] == perturbed["optimum"] == "0"
                and base["beta"] == perturbed["beta"] == 0
                and base["value_horizon"] == perturbed["value_horizon"] == 1
                and base["full_horizon"] == perturbed["full_horizon"] == target + 1,
                "separation invariants")
        require(base["late_cost_gap"] == "infinity", "empty late family")
        require(Fraction(certificate["ell_one_distance"])
                == Fraction(certificate["epsilon"]) > 0, "arbitrarily small distance")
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


def build_audit() -> dict:
    finite = finite_essential_gap_audit()
    drops = symbolic_downward_jump_audit()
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


def witness_payload(result: dict) -> dict:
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


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.essential-gap-semicontinuity.witness.v1", "schema")
    require(payload["round"] == 53
            and payload["claim_ids"] == ["B01-T147", "B01-T148"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 53, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "weighted_instance_count": payload["result"]["finite_essential_gap_audit"][
            "weighted_instance_count"],
        "displayed_candidate_row_count": payload["result"][
            "symbolic_downward_jump_audit"]["displayed_candidate_row_count"],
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
