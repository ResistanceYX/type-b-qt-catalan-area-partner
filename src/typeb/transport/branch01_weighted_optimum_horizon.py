"""Branch 01 round 046: weighted optimum stabilization before full stabilization.

The construction assigns each non-global family its first missed-edge time and
combines explicit blocking-time certificates.  Finite subset and weight searches
are separately named audits.  No saved target, solver, or witness fitting is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

from . import branch01_finite_dual_certificate as dual
from . import branch01_layered_finite_edge_horizon as layered

Family = tuple[tuple[int, ...], ...]
Layer = tuple[tuple[int, ...], ...]
TimedLayer = tuple[int, Layer]
TimedEdge = tuple[int, tuple[int, ...]]
require = dual.require
VerificationError = dual.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-weighted-optimum-horizon.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "9c07be33ee04abd58185ce7435e07d0551bca34e983d29299e5c110f0c75807c"
)


def first_occurrences(normalized: tuple[TimedEdge, ...]) -> dict[tuple[int, ...], int]:
    """First occurrence of every explicitly supplied distinct global edge."""
    return {edge: min(order for order, current in normalized if current == edge)
            for _, edge in normalized}


def first_blocking_time(selected: tuple[int, ...],
                        first: dict[tuple[int, ...], int]) -> int:
    """For non-global S, return min{t_H: H is global and misses S}."""
    require(tuple(sorted(set(selected))) == selected, selected)
    chosen = set(selected)
    missed = [order for edge, order in first.items() if not chosen.intersection(edge)]
    require(missed, (selected, "a global transversal has no blocking time"))
    return min(missed)


def stabilization_horizons(cheap_blocking_times: tuple[int, ...],
                           low_non_global_blocking_times: tuple[int, ...],
                           essential_first_times: tuple[int, ...]) -> dict:
    """Combine proof-derived b_S certificates; no candidate search occurs here."""
    require(all(type(value) is int and value >= 0
                for value in cheap_blocking_times), cheap_blocking_times)
    require(all(type(value) is int and value >= 0
                for value in low_non_global_blocking_times),
            low_non_global_blocking_times)
    require(all(type(value) is int and value >= 0
                for value in essential_first_times), essential_first_times)
    beta = max(cheap_blocking_times, default=0)
    gamma = max(low_non_global_blocking_times, default=0)
    tau = max(essential_first_times, default=0)
    require(beta <= gamma <= tau, (beta, gamma, tau))
    return {
        "beta": beta, "gamma": gamma, "tau": tau,
        "value_horizon": 1 + beta,
        "optimal_level_horizon": 1 + gamma,
        "full_horizon": 1 + tau,
        "horizon_chain": [1 + beta, 1 + gamma, 1 + tau],
    }


def timed_data(universe: tuple[int, ...], timed_layers: tuple[TimedLayer, ...]):
    """Finite replay normalization; the proved theorem itself allows arbitrary U."""
    essential, essential_first, normalized = layered.essential_layer_data(
        universe, timed_layers)
    first = first_occurrences(normalized)
    tau = max(essential_first.values(), default=0)
    return essential, essential_first, first, normalized, tau


def separation_layers(a: int, r: int) -> tuple[TimedLayer, ...]:
    """Arbitrary 0<a<r model separating value, optimum set, and full horizons."""
    require(type(a) is int and type(r) is int and 0 < a < r, (a, r))
    return ((0, ((1, 2), (3, 4), (3, 5))),
            (a, ((1,),)), (r, ((3,),)))


def direct_state_audit(candidates: Family, normalized: tuple[TimedEdge, ...],
                       costs: dict[tuple[int, ...], int], horizon: int,
                       global_optimum: int) -> dict:
    """Finite target audit of one prefix, not part of the proof construction."""
    early_edges = tuple(edge for order, edge in normalized if order < horizon)
    early = tuple(candidate for candidate in candidates
                  if dual.hits_every_edge(candidate, early_edges))
    value = min(costs[candidate] for candidate in early)
    minimizers = tuple(candidate for candidate in early if costs[candidate] == value)
    optimal_level = tuple(candidate for candidate in early
                          if costs[candidate] <= global_optimum)
    return {"early": early, "value": value, "minimizers": minimizers,
            "optimal_level": optimal_level}


def finite_weighted_presentations_audit() -> dict:
    """Exhaust 520 timed presentations and weights in {0,1,2} on |U|=1,2."""
    totals = {
        "presentation_count": 0,
        "empty_global_presentation_count": 0,
        "weighted_instance_count": 0,
        "candidate_cost_checks": 0,
        "non_global_blocking_time_checks": 0,
        "horizon_chain_checks": 0,
        "horizon_checks": 0,
        "value_exact_checks": 0,
        "optimal_level_exact_checks": 0,
        "minimizer_set_exact_checks": 0,
        "full_exact_checks": 0,
        "strict_value_optimal_count": 0,
        "strict_optimal_full_count": 0,
        "all_three_strict_count": 0,
        "all_three_equal_count": 0,
    }
    distributions = {name: {str(horizon): 0 for horizon in (1, 2, 3)}
                     for name in ("value", "optimal_level", "full")}
    examples = {}
    for size in (1, 2):
        universe = tuple(range(1, size + 1))
        layers = layered.layer_families_audit(universe)
        candidates = tuple(sorted(dual.mask_subsets(universe),
                                  key=lambda edge: (len(edge), edge)))
        for zeroth_layer in layers:
            for first_layer in layers:
                for second_layer in layers:
                    raw = ((0, zeroth_layer), (1, first_layer), (2, second_layer))
                    essential, essential_first, first, normalized, tau = timed_data(
                        universe, raw)
                    all_edges = tuple(first)
                    global_families = tuple(
                        candidate for candidate in candidates
                        if dual.hits_every_edge(candidate, all_edges))
                    global_set = set(global_families)
                    blocking = {}
                    for candidate in candidates:
                        if candidate not in global_set:
                            blocking[candidate] = first_blocking_time(candidate, first)
                            require(blocking[candidate] <= tau,
                                    (universe, raw, candidate, blocking[candidate], tau))
                    totals["presentation_count"] += 1
                    totals["empty_global_presentation_count"] += not normalized
                    for weights in itertools.product(range(3), repeat=size):
                        costs = {candidate: sum(weights[universe.index(vertex)]
                                                for vertex in candidate)
                                 for candidate in candidates}
                        totals["candidate_cost_checks"] += len(candidates)
                        global_optimum = min(costs[candidate]
                                             for candidate in global_families)
                        global_minimizers = tuple(
                            candidate for candidate in global_families
                            if costs[candidate] == global_optimum)
                        cheap = []
                        low_non_global = []
                        for candidate, order in blocking.items():
                            totals["non_global_blocking_time_checks"] += 1
                            if costs[candidate] < global_optimum:
                                cheap.append(order)
                            if costs[candidate] <= global_optimum:
                                low_non_global.append(order)
                        horizons = stabilization_horizons(
                            tuple(cheap), tuple(low_non_global),
                            tuple(essential_first.values()))
                        require(horizons["tau"] == tau
                                and horizons["horizon_chain"] == sorted(
                                    horizons["horizon_chain"]), horizons)
                        totals["horizon_chain_checks"] += 1
                        for name in distributions:
                            distributions[name][str(horizons[name + "_horizon"])] += 1
                        value_horizon = horizons["value_horizon"]
                        level_horizon = horizons["optimal_level_horizon"]
                        full_horizon = horizons["full_horizon"]
                        totals["strict_value_optimal_count"] += (
                            value_horizon < level_horizon)
                        totals["strict_optimal_full_count"] += (
                            level_horizon < full_horizon)
                        totals["all_three_strict_count"] += (
                            value_horizon < level_horizon < full_horizon)
                        totals["all_three_equal_count"] += (
                            value_horizon == level_horizon == full_horizon)
                        for horizon in (1, 2, 3):
                            state = direct_state_audit(
                                candidates, normalized, costs, horizon, global_optimum)
                            value_exact = state["value"] == global_optimum
                            level_exact = state["optimal_level"] == global_minimizers
                            minimizer_exact = state["minimizers"] == global_minimizers
                            full_exact = state["early"] == global_families
                            require(value_exact == (horizon >= value_horizon),
                                    (universe, raw, weights, horizon, "value"))
                            require(level_exact == (horizon >= level_horizon),
                                    (universe, raw, weights, horizon, "optimal level"))
                            require(minimizer_exact == level_exact,
                                    (universe, raw, weights, horizon, "minimizers"))
                            require(full_exact == (horizon >= full_horizon),
                                    (universe, raw, weights, horizon, "full"))
                            totals["horizon_checks"] += 1
                            totals["value_exact_checks"] += value_exact
                            totals["optimal_level_exact_checks"] += level_exact
                            totals["minimizer_set_exact_checks"] += minimizer_exact
                            totals["full_exact_checks"] += full_exact
                        totals["weighted_instance_count"] += 1
                        key = (universe, zeroth_layer, first_layer, second_layer)
                        if key == ((1,), (), (), ()) and weights == (2,):
                            require(global_optimum == 0 and global_minimizers == ((),)
                                    and horizons["horizon_chain"] == [1, 1, 1],
                                    (key, weights, "empty global example"))
                            examples["empty_global_positive_weight"] = {
                                "weights": [2], "global_optimum": 0,
                                "global_minimizers": [[]],
                                "horizons": horizons["horizon_chain"],
                            }
                        if (key == ((1,), (), ((1,),), ()) and weights == (0,)):
                            require(horizons["horizon_chain"] == [1, 2, 2],
                                    (key, weights, "zero-weight example"))
                            examples["zero_weight_value_before_optimal_set"] = {
                                "weights": [0], "global_optimum": 0,
                                "global_minimizers": [[1]],
                                "horizons": horizons["horizon_chain"],
                                "empty_family_first_blocking_time": 1,
                            }
    require(totals["presentation_count"] == 520
            and totals["empty_global_presentation_count"] == 2
            and totals["weighted_instance_count"] == 4632
            and len(examples) == 2, (totals, examples))
    return {
        **totals,
        "universe_sizes": [1, 2], "weights_audited": [0, 1, 2],
        "weight_vectors_by_universe_size": {"1": 3, "2": 9},
        "audited_horizons": [1, 2, 3],
        "horizon_distributions": distributions,
        "examples": examples,
        "finite_audits_replace_arbitrary_weight_proof": False,
        "violation_count": 0,
    }


def separation_family_audit() -> dict:
    """Finite direct checks of the arbitrary two-parameter symbolic separation."""
    models = []
    checks = 0
    for a, r in ((1, 2), (1, 4), (3, 7)):
        universe = (1, 2, 3, 4, 5)
        raw = separation_layers(a, r)
        essential, essential_first, first, normalized, tau = timed_data(universe, raw)
        require(essential == ((1,), (3,)) and tau == r,
                (a, r, essential, tau))
        candidates = tuple(sorted(dual.mask_subsets(universe),
                                  key=lambda edge: (len(edge), edge)))
        costs = {candidate: len(candidate) for candidate in candidates}
        global_families = tuple(candidate for candidate in candidates
                                if dual.hits_every_edge(candidate, tuple(first)))
        global_set = set(global_families)
        global_optimum = min(costs[candidate] for candidate in global_families)
        global_minimizers = tuple(candidate for candidate in global_families
                                  if costs[candidate] == global_optimum)
        require(global_optimum == 2 and global_minimizers == ((1, 3),),
                (a, r, global_optimum, global_minimizers))
        cheap = []
        low_non_global = []
        for candidate in candidates:
            if candidate in global_set:
                continue
            order = first_blocking_time(candidate, first)
            if costs[candidate] < global_optimum:
                cheap.append(order)
                require(order == 0, (a, r, candidate, order))
            if costs[candidate] <= global_optimum:
                low_non_global.append(order)
                require(order <= a, (a, r, candidate, order))
        require((2, 3) not in global_set
                and first_blocking_time((2, 3), first) == a, (a, r))
        horizons = stabilization_horizons(
            tuple(cheap), tuple(low_non_global), tuple(essential_first.values()))
        require(horizons["horizon_chain"] == [1, a + 1, r + 1], horizons)
        checked_horizons = sorted({1, a, a + 1, r, r + 1})
        for horizon in checked_horizons:
            state = direct_state_audit(
                candidates, normalized, costs, horizon, global_optimum)
            require(state["value"] == global_optimum, (a, r, horizon, "value"))
            require((state["optimal_level"] == global_minimizers)
                    == (horizon >= a + 1), (a, r, horizon, "optimal level"))
            require((state["minimizers"] == global_minimizers)
                    == (horizon >= a + 1), (a, r, horizon, "minimizers"))
            require((state["early"] == global_families)
                    == (horizon >= r + 1), (a, r, horizon, "full"))
            checks += 1
        if r > a:
            state = direct_state_audit(
                candidates, normalized, costs, r, global_optimum)
            require((1, 4, 5) in state["early"]
                    and (1, 4, 5) not in global_set, (a, r, "large residual"))
        models.append({
            "a": a, "r": r, "unit_weights": True,
            "essential_edges": [[1], [3]],
            "global_optimum": 2, "global_minimizers": [[1, 3]],
            "value_horizon": 1, "optimal_level_horizon": a + 1,
            "full_horizon": r + 1,
            "strict_separation": True,
            "checked_horizons": checked_horizons,
            "large_non_global_witness_before_r_plus_one": [1, 4, 5],
        })
    return {
        "arbitrary_parameters": "integers a,r with 0<a<r",
        "initial_edges": [[1, 2], [3, 4], [3, 5]],
        "edge_at_a": [1], "edge_at_r": [3],
        "general_formula": [1, "a+1", "r+1"],
        "audited_models": models,
        "direct_horizon_checks": checks,
        "finite_models_replace_arbitrary_parameter_proof": False,
        "violation_count": 0,
    }


def infinite_value_boundary_audit() -> dict:
    """Symbolic N_0 singleton layers with w(0)=1 and all other weights zero."""
    checked_horizons = (1, 2, 3, 5, 8)
    checks = 0
    for horizon in checked_horizons:
        initial_segment = tuple(range(horizon))
        require(all(order in initial_segment for order in range(horizon)),
                (horizon, "early singleton hitting"))
        require(0 in initial_segment and len(initial_segment) == horizon,
                (horizon, "unit initial-segment cost"))
        # I_T misses the first future singleton {T}; every cheap family misses {0}.
        first_future = min(set(range(horizon + 1)) - set(initial_segment))
        require(horizon not in initial_segment and first_future == horizon,
                (horizon, "non-global optimal-level witness"))
        require(first_blocking_time((), {(0,): 0}) == 0,
                (horizon, "cheap families blocked at zero"))
        checks += 1
    return {
        "universe": "N_0", "layer_at_order_m": "{{m}}",
        "weights": "w(0)=1 and w(n)=0 for n>=1",
        "global_transversal": "N_0", "global_optimum": 1,
        "global_minimizers": ["N_0"],
        "early_transversals_at_T": "all subsets containing {0,...,T-1}",
        "initial_segment_cost_at_T": 1,
        "beta": 0, "gamma": "infinity", "tau": "infinity",
        "value_horizon": 1,
        "optimal_level_horizon": "infinity",
        "full_horizon": "infinity",
        "non_global_optimal_level_witness_at_T": "{0,...,T-1}",
        "first_blocking_time_of_that_witness": "T",
        "checked_horizons": list(checked_horizons),
        "symbolic_checks": checks,
        "finite_value_stabilization_does_not_imply_finite_optimal_level_or_full": True,
        "infinite_sets_enumerated": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    return {
        "finite_weighted_presentations": finite_weighted_presentations_audit(),
        "parameter_separation": separation_family_audit(),
        "infinite_value_boundary": infinite_value_boundary_audit(),
        "scope": {
            "ground_set": "arbitrary nonempty",
            "weights": "arbitrary nonnegative real vertex weights with additive subset cost",
            "global_optimum_attainment_assumed": True,
            "finite_essential_basis_implies_attainment": True,
            "finite_essential_basis_does_not_require_finite_layers": True,
            "first_blocking_time_formula_proved": True,
            "optimal_value_all_positive_horizons_classified": True,
            "optimal_level_and_minimizer_sets_all_positive_horizons_classified": True,
            "value_optimal_level_full_chain_proved": True,
            "arbitrary_two_parameter_strict_separation_proved": True,
            "infinite_value_only_stabilization_example_proved": True,
            "finite_audits_replace_general_proofs": False,
            "arbitrary_infinite_coefficient_sequence_algorithm_claimed": False,
            "non_affine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": 0,
    }


def canonical_bytes(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value: object) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.weighted-optimum-horizon.witness.v1",
        "round": 46, "claim_ids": ["B01-T133", "B01-T134"],
        "claims": [
            "For finite-edge timed hypergraphs on an arbitrary ground set with arbitrary nonnegative additive weights and an attained finite global optimum mu, every non-global S has first blocking time b_S equal to the earliest first-occurrence time of a global edge missed by S, and S is early-admissible at T iff b_S>=T. The suprema beta over w(S)<mu and gamma over non-global w(S)<=mu classify optimal-value and optimal-level/minimizer-set stabilization by T>beta and T>gamma, including infinite cases. Finite edges give beta<=gamma<=tau; a finite essential basis makes attainment automatic and all three horizons finite without requiring finite layers.",
            "For arbitrary integers 0<a<r, the five-vertex unit-weight model with initial edges {1,2},{3,4},{3,5}, edge {1} at a, and edge {3} at r has value horizon 1, optimal-level and minimizer-set horizon a+1, and full horizon r+1, all strictly separated. Singleton layers on N_0 with w(0)=1 and all other weights zero have value horizon 1 but infinite optimal-level and full horizons, so value stabilization alone does not certify either stronger conclusion.",
        ],
        "main_module": "src/typeb/transport/branch01_weighted_optimum_horizon.py",
        "independent_verifier": "测试/只读分支01第046轮加权最优稳定截断验证.py",
        "theorem": "文档/分支01/定理/有限边分层计时超图的最优值与最优解截断.md",
        "previous_round_witness": "见证/运输/branch01-layered-finite-edge-horizon.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only explicit first occurrences, first missed-edge times, and supplied blocking-time certificates construct the horizons. Finite subset and weight enumeration, direct prefix optimization, and minimizer comparisons are separately named audits. Infinite examples use symbolic predicates. No saved target, solver, witness fitting, or coefficient search is used.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.weighted-optimum-horizon.witness.v1",
            "schema")
    require(payload["round"] == 46
            and payload["claim_ids"] == ["B01-T133", "B01-T134"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 46, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "weighted_instance_count": payload["result"][
            "finite_weighted_presentations"]["weighted_instance_count"],
        "parameter_separation_model_count": len(payload["result"][
            "parameter_separation"]["audited_models"]),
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
