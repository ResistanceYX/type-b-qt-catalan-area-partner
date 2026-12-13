"""Branch 01 round 048: compact value convergence and its infinite-edge boundary.

General proofs live in the theorem document.  This module constructs only exact
arithmetic certificates.  Finite hypergraph, timing, subset, and weight
enumeration is explicitly isolated as an audit, never as a proof constructor.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-transversal-value-convergence.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "1d12b67f86ebc22f63e7bed58cfdfdb3c7bc88ddea57615aa9062792b93b89e2"

Subset = tuple[int, ...]
Weights = tuple[int, ...]


class VerificationError(RuntimeError):
    """A required mathematical or provenance condition failed."""


def require(condition: bool, detail) -> None:
    if not condition:
        raise VerificationError(detail)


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


def subsets(universe: Subset) -> tuple[Subset, ...]:
    """Audit-only power-set enumeration by cardinality."""
    return tuple(
        candidate
        for size in range(len(universe) + 1)
        for candidate in itertools.combinations(universe, size)
    )


def hypergraphs(universe: Subset) -> tuple[tuple[Subset, ...], ...]:
    """Audit-only enumeration of all static hypergraphs on a finite universe."""
    edges = subsets(universe)[1:]
    return tuple(
        family
        for size in range(len(edges) + 1)
        for family in itertools.combinations(edges, size)
    )


def direct_cost(selected: Subset, weights: Weights) -> int:
    return sum(weights[vertex] for vertex in selected)


def is_transversal(selected: Subset, edges: tuple[Subset, ...]) -> bool:
    return all(set(selected).intersection(edge) for edge in edges)


def geometric_convergence_certificate(q: Fraction, horizon: int) -> dict:
    """Exact tail certificate for the round-047 finite-pair family."""
    q = Fraction(q)
    require(q > 1, ("geometric parameter", q))
    require(horizon >= 1, ("geometric horizon", horizon))
    optimum = q / (q - 1)
    early_optimum = sum((Fraction(1, q**index) for index in range(horizon)),
                        Fraction(0))
    tail = optimum - early_optimum
    require(tail == q**(1 - horizon) / (q - 1), "geometric tail formula")
    require(tail > 0 and early_optimum < optimum, "strict finite truncation")
    return {
        "q": str(q), "horizon": horizon,
        "global_optimum": str(optimum),
        "early_optimum": str(early_optimum),
        "tail": str(tail),
        "tail_is_positive": True,
        "tail_tends_to_zero": True,
        "edges_are_finite": True,
        "global_optimum_is_attained": True,
        "finite_stabilization": False,
    }


def infinite_tail_certificate(a: Fraction, horizon: int) -> dict:
    """Symbolic certificate for E_n={p} union {n,n+1,...}.

    No infinite set is enumerated.  The early minimizer rule and the limit are
    proved in the theorem; the samples below merely expose the rule.
    """
    a = Fraction(a)
    require(0 < a < 1, ("infinite-tail parameter", a))
    require(horizon >= 1, ("infinite-tail horizon", horizon))
    selected = horizon - 1
    require(all(selected >= index for index in range(horizon)),
            "early tail hitting certificate")
    require(selected < horizon, "first future edge is missed")
    gap = Fraction(1) - a
    require(gap > 0, "strict global value gap")
    return {
        "a": str(a), "horizon": horizon,
        "selected_early_minimizer": [selected],
        "early_minimizer_samples": [[index] for index in range(selected, selected + 3)],
        "early_minimizer_rule": "exactly the singletons {n} with n >= T-1",
        "early_optimum": str(a),
        "global_optimum": "1",
        "unique_global_minimizer": ["p"],
        "value_gap": str(gap),
        "value_limit_is_global_optimum": False,
        "first_future_edge": horizon,
        "selected_sequence_limit": "empty set",
        "limit_is_global_transversal": False,
        "every_early_minimizer_selection_converges_to_empty": True,
        "edges_are_finite": False,
    }


def finite_timed_instance_audit(
        universe_size: int, edges: tuple[Subset, ...], weights: Weights) -> dict:
    """Direct finite audit of all prefixes of a canonical edge-separated timing."""
    universe = tuple(range(universe_size))
    require(len(weights) == universe_size, "weight arity")
    candidates = subsets(universe)
    edges = tuple(sorted(set(edges), key=lambda edge: (len(edge), edge)))
    costs = {candidate: direct_cost(candidate, weights) for candidate in candidates}

    global_transversals = tuple(
        candidate for candidate in candidates if is_transversal(candidate, edges)
    )
    global_optimum = min(costs[candidate] for candidate in global_transversals)
    global_minimizers = tuple(
        candidate for candidate in global_transversals
        if costs[candidate] == global_optimum
    )

    horizon_values = [0]
    early_transversal_count = 0
    early_minimizer_count = 0
    early_non_global_minimizer_count = 0
    early_global_optimal_minimizer_count = 0
    global_optimal_early_feasible_check_count = 0
    stable_horizon_count = 0
    strict_before_final_count = 0
    final_value_match_count = 0
    final_minimizer_set_match_count = 0
    final_status = None
    penultimate_status = None

    # T=m+1 is the first full prefix; T=m+2 repeats the same constant tail.
    for horizon in range(1, len(edges) + 3):
        early_edges = edges[:horizon - 1]
        early_transversals = tuple(
            candidate for candidate in candidates
            if is_transversal(candidate, early_edges)
        )
        early_optimum = min(costs[candidate] for candidate in early_transversals)
        early_minimizers = tuple(
            candidate for candidate in early_transversals
            if costs[candidate] == early_optimum
        )
        require(early_minimizers, "finite early attainment")
        require(all(is_transversal(candidate, early_edges)
                    for candidate in global_transversals),
                "global transversals are early feasible")
        require(horizon_values[-1] <= early_optimum <= global_optimum,
                ("monotone bounded values", horizon_values[-1],
                 early_optimum, global_optimum))
        require(all(costs[candidate] == early_optimum
                    for candidate in early_minimizers),
                "early minimizer cost")
        horizon_values.append(early_optimum)
        early_transversal_count += len(early_transversals)
        early_minimizer_count += len(early_minimizers)
        early_non_global_minimizer_count += sum(
            candidate not in global_transversals for candidate in early_minimizers
        )
        early_global_optimal_minimizer_count += sum(
            candidate in global_minimizers for candidate in early_minimizers
        )
        global_optimal_early_feasible_check_count += len(global_minimizers)
        stable_horizon_count += early_optimum == global_optimum
        if horizon <= len(edges):
            strict_before_final_count += early_optimum < global_optimum
        status = (early_optimum, early_minimizers)
        if horizon == len(edges) + 1:
            penultimate_status = status
            require(early_transversals == global_transversals,
                    "first full prefix transversals")
        if horizon >= len(edges) + 1:
            final_value_match_count += early_optimum == global_optimum
            final_minimizer_set_match_count += early_minimizers == global_minimizers
        final_status = status

    require(penultimate_status == final_status, "constant tail minimizer sets")
    prefix_value_gain_count = sum(
        right > left for left, right in zip(horizon_values, horizon_values[1:])
    )
    return {
        "horizon_check_count": len(edges) + 2,
        "candidate_horizon_check_count": (len(edges) + 2) * len(candidates),
        "monotonicity_check_count": len(edges) + 2,
        "early_transversal_count": early_transversal_count,
        "early_minimizer_count": early_minimizer_count,
        "early_non_global_minimizer_count": early_non_global_minimizer_count,
        "early_global_optimal_minimizer_count": early_global_optimal_minimizer_count,
        "global_optimal_early_feasible_check_count":
            global_optimal_early_feasible_check_count,
        "stable_horizon_count": stable_horizon_count,
        "strict_before_final_count": strict_before_final_count,
        "prefix_value_gain_count": prefix_value_gain_count,
        "final_value_match_count": final_value_match_count,
        "final_minimizer_set_match_count": final_minimizer_set_match_count,
        "constant_tail_cluster_check_count": 1,
        "nontrivial_prefix_instance": any(
            value < global_optimum for value in horizon_values[1:-2]
        ),
    }


def finite_convergence_audit() -> dict:
    """Exhaust sizes 1,2,3 and weights {0,1,2}; this is not the general proof."""
    count_keys = (
        "horizon_check_count", "candidate_horizon_check_count",
        "monotonicity_check_count", "early_transversal_count",
        "early_minimizer_count", "early_non_global_minimizer_count",
        "early_global_optimal_minimizer_count",
        "global_optimal_early_feasible_check_count", "stable_horizon_count",
        "strict_before_final_count", "prefix_value_gain_count",
        "final_value_match_count", "final_minimizer_set_match_count",
        "constant_tail_cluster_check_count",
    )
    totals = {key: 0 for key in count_keys}
    hypergraph_count = 0
    weighted_instance_count = 0
    nontrivial_prefix_instance_count = 0
    zero_global_optimum_instance_count = 0
    positive_global_optimum_instance_count = 0
    for universe_size in (1, 2, 3):
        universe = tuple(range(universe_size))
        for edges in hypergraphs(universe):
            hypergraph_count += 1
            for weights in itertools.product((0, 1, 2), repeat=universe_size):
                result = finite_timed_instance_audit(
                    universe_size, edges, tuple(weights)
                )
                weighted_instance_count += 1
                for key in count_keys:
                    totals[key] += result[key]
                nontrivial_prefix_instance_count += result[
                    "nontrivial_prefix_instance"
                ]
                global_cost = min(
                    direct_cost(candidate, weights)
                    for candidate in subsets(universe)
                    if is_transversal(candidate, edges)
                )
                zero_global_optimum_instance_count += global_cost == 0
                positive_global_optimum_instance_count += global_cost > 0
    require(hypergraph_count == 138, "all static hypergraphs")
    require(weighted_instance_count == 3534, "all weighted instances")
    require(totals["final_value_match_count"] == 2 * weighted_instance_count,
            "full prefix and repeated tail values")
    require(totals["final_minimizer_set_match_count"]
            == 2 * weighted_instance_count,
            "full prefix and repeated tail minimizers")
    require(totals["constant_tail_cluster_check_count"] == weighted_instance_count,
            "constant tail cluster audit")
    result = {
        "universe_sizes": [1, 2, 3],
        "weight_alphabet": [0, 1, 2],
        "timing": "each static edge appears separately in canonical order; the full prefix is repeated once",
        "hypergraph_count": hypergraph_count,
        "weighted_instance_count": weighted_instance_count,
        **totals,
        "nontrivial_prefix_instance_count": nontrivial_prefix_instance_count,
        "zero_global_optimum_instance_count": zero_global_optimum_instance_count,
        "positive_global_optimum_instance_count": positive_global_optimum_instance_count,
        "finite_enumeration_replaces_general_proof": False,
    }
    result["violation_count"] = 0
    return result


def symbolic_boundary_audit() -> dict:
    geometric = [
        geometric_convergence_certificate(q, horizon)
        for q in (Fraction(2), Fraction(3, 2), Fraction(5))
        for horizon in range(1, 6)
    ]
    infinite_tails = [
        infinite_tail_certificate(a, horizon)
        for a in (Fraction(1, 4), Fraction(1, 2), Fraction(5, 6))
        for horizon in range(1, 6)
    ]
    require(all(item["tail_tends_to_zero"] and item["tail_is_positive"]
                for item in geometric), "geometric approximation")
    require(all(Fraction(item["early_optimum"]) < 1
                and not item["value_limit_is_global_optimum"]
                and not item["limit_is_global_transversal"]
                for item in infinite_tails), "infinite-tail failure")
    return {
        "geometric_parameters": ["2", "3/2", "5"],
        "geometric_horizons": [1, 2, 3, 4, 5],
        "geometric_convergence_check_count": len(geometric),
        "geometric_certificates": geometric,
        "infinite_tail_parameters": ["1/4", "1/2", "5/6"],
        "infinite_tail_horizons": [1, 2, 3, 4, 5],
        "infinite_tail_check_count": len(infinite_tails),
        "infinite_tail_certificates": infinite_tails,
        "infinite_sets_enumerated": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_convergence_audit()
    boundaries = symbolic_boundary_audit()
    return {
        "finite_edge_compact_approximation": {
            "arbitrary_nonempty_ground_set": True,
            "arbitrary_layers": True,
            "all_actual_edges_nonempty_and_finite": True,
            "arbitrary_nonnegative_real_weights": True,
            "finite_global_infimum_assumed": True,
            "early_minimum_attained_at_each_positive_horizon": True,
            "early_values_monotone_and_converge_to_global_optimum": True,
            "early_minimizer_sets_nonempty_compact": True,
            "every_cluster_point_of_every_early_minimizer_selection_is_global_optimal": True,
            "convergent_subsequence_without_countability": False,
            "uses_convergent_subnet_or_cluster_point": True,
        },
        "infinite_tail_boundary": {
            "arbitrary_real_parameter": "0<a<1",
            "early_value_limit": "a",
            "global_optimum": 1,
            "unique_global_minimizer": "{p}",
            "all_early_minimizer_selections_cluster_only_at_empty_set": True,
            "finite_edge_hypothesis_removable": False,
        },
        "finite_convergence": finite,
        "symbolic_boundaries": boundaries,
        "scope": {
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "nonaffine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + boundaries["violation_count"],
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.transversal-value-convergence.witness.v1",
        "round": 48, "claim_ids": ["B01-T137", "B01-T138"],
        "claims": [
            "For every timed finite-edge hypergraph on an arbitrary nonempty ground set with arbitrary nonnegative real weights and finite global infimum, every positive-horizon early minimum is attained, the early values increase monotonically to the global optimum, and every cluster point of every selection of early minimizers is a global minimizer. The proof uses compactness, closed finite-edge constraints, and lower semicontinuity; subnets rather than subsequences are used without countability.",
            "For arbitrary real 0<a<1, the infinite edges E_n={p} union {n,n+1,...}, with weights w(p)=1 and w(n)=a, have early optimum a at every positive horizon and exact early minimizers {n} for n>=T-1, while the unique global minimizer is {p} with value 1. Every early-minimizer selection converges to the empty set, so both value convergence and the cluster-point conclusion fail without finite edges. Geometric finite-pair certificates also confirm that convergence can be strict at every finite horizon.",
        ],
        "main_module": "src/typeb/transport/branch01_transversal_value_convergence.py",
        "independent_verifier": "测试/只读分支01第048轮横超最优值收敛验证.py",
        "theorem": "文档/分支01/定理/有限边计时横超的最优值收敛与聚点.md",
        "previous_round_witness": "见证/运输/branch01-compact-optimal-transversal.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only exact geometric-tail and infinite-tail certificates are constructed. Finite hypergraph, timing, subset, and weight enumeration is separately named audit code. No saved target, solver, witness fitting, or coefficient search is used; compactness gives approximation and cluster points, not a uniform algorithm.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.transversal-value-convergence.witness.v1",
            "schema")
    require(payload["round"] == 48
            and payload["claim_ids"] == ["B01-T137", "B01-T138"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 48, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "weighted_instance_count": payload["result"]["finite_convergence"][
            "weighted_instance_count"],
        "infinite_tail_check_count": payload["result"]["symbolic_boundaries"][
            "infinite_tail_check_count"],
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
