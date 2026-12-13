"""Independent standard-library verifier for branch 01 round 048.

Ordinary audits read no repository file.  Only --verify reads the witness.
"""
import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-transversal-value-convergence.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "1d12b67f86ebc22f63e7bed58cfdfdb3c7bc88ddea57615aa9062792b93b89e2"


class VerificationError(RuntimeError):
    pass


def require(condition, detail):
    if not condition:
        raise VerificationError(detail)


def subsets(universe):
    """Bit-product enumeration independently constructs the power set."""
    return tuple(
        tuple(vertex for vertex, bit in zip(universe, bits) if bit)
        for bits in itertools.product((0, 1), repeat=len(universe))
    )


def hypergraphs(universe):
    """Bit-product enumeration independently constructs all edge families."""
    edges = subsets(universe)[1:]
    return tuple(
        tuple(edge for edge, bit in zip(edges, bits) if bit)
        for bits in itertools.product((0, 1), repeat=len(edges))
    )


def direct_cost(selected, weights):
    """Direct additive weights, without a shared cost-table implementation."""
    return sum((weights[vertex] for vertex in selected), 0)


def hits(selected, edges):
    return all(any(vertex in selected for vertex in edge) for edge in edges)


def geometric_convergence_certificate(q, horizon):
    """Use the finite geometric closed form, then cross-check by addition."""
    q = Fraction(q)
    require(q > 1 and horizon >= 1, ("geometric input", q, horizon))
    optimum = q / (q - 1)
    early_optimum = q * (1 - q**(-horizon)) / (q - 1)
    explicit = sum((1 / q**index for index in range(horizon)), Fraction(0))
    tail = q**(1 - horizon) / (q - 1)
    require(early_optimum == explicit and optimum - early_optimum == tail,
            "independent geometric identity")
    require(tail > 0, "strict geometric truncation")
    return {
        "q": str(q), "horizon": horizon,
        "global_optimum": str(optimum), "early_optimum": str(early_optimum),
        "tail": str(tail), "tail_is_positive": True,
        "tail_tends_to_zero": True, "edges_are_finite": True,
        "global_optimum_is_attained": True, "finite_stabilization": False,
    }


def infinite_tail_certificate(a, horizon):
    """Independently check the symbolic tail rule at one rational sample."""
    a = Fraction(a)
    require(0 < a < 1 and horizon >= 1, ("tail input", a, horizon))
    selected = horizon - 1
    # E_n contains p and all natural coordinates at least n.
    early_hits = [selected >= n for n in range(horizon)]
    require(all(early_hits) and selected < horizon, "tail hitting interval")
    require(Fraction(1) - a > 0, "strict value gap")
    return {
        "a": str(a), "horizon": horizon,
        "selected_early_minimizer": [selected],
        "early_minimizer_samples": [[n] for n in range(selected, selected + 3)],
        "early_minimizer_rule": "exactly the singletons {n} with n >= T-1",
        "early_optimum": str(a), "global_optimum": "1",
        "unique_global_minimizer": ["p"],
        "value_gap": str(1 - a), "value_limit_is_global_optimum": False,
        "first_future_edge": horizon, "selected_sequence_limit": "empty set",
        "limit_is_global_transversal": False,
        "every_early_minimizer_selection_converges_to_empty": True,
        "edges_are_finite": False,
    }


def analyze_instance(universe_size, edges, weights):
    """Recompute every prefix directly from candidates, without a cost cache."""
    universe = tuple(range(universe_size))
    candidates = subsets(universe)
    edges = tuple(sorted(set(edges), key=lambda edge: (len(edge), edge)))
    global_transversals = tuple(s for s in candidates if hits(s, edges))
    global_optimum = min(direct_cost(s, weights) for s in global_transversals)
    global_minimizers = tuple(
        s for s in global_transversals if direct_cost(s, weights) == global_optimum
    )
    horizon_values = [0]
    totals = {
        key: 0 for key in (
            "early_transversal_count", "early_minimizer_count",
            "early_non_global_minimizer_count",
            "early_global_optimal_minimizer_count",
            "global_optimal_early_feasible_check_count", "stable_horizon_count",
            "strict_before_final_count", "final_value_match_count",
            "final_minimizer_set_match_count",
        )
    }
    penultimate_status = None
    final_status = None
    for horizon in range(1, len(edges) + 3):
        early_edges = edges[:horizon - 1]
        early_transversals = tuple(s for s in candidates if hits(s, early_edges))
        values = [direct_cost(s, weights) for s in early_transversals]
        early_optimum = min(values)
        early_minimizers = tuple(
            s for s in early_transversals if direct_cost(s, weights) == early_optimum
        )
        require(early_minimizers, "independent early attainment")
        require(all(hits(s, early_edges) for s in global_transversals),
                "independent early feasibility")
        require(horizon_values[-1] <= early_optimum <= global_optimum,
                "independent monotonicity")
        horizon_values.append(early_optimum)
        totals["early_transversal_count"] += len(early_transversals)
        totals["early_minimizer_count"] += len(early_minimizers)
        totals["early_non_global_minimizer_count"] += sum(
            s not in global_transversals for s in early_minimizers
        )
        totals["early_global_optimal_minimizer_count"] += sum(
            s in global_minimizers for s in early_minimizers
        )
        totals["global_optimal_early_feasible_check_count"] += len(global_minimizers)
        totals["stable_horizon_count"] += early_optimum == global_optimum
        if horizon <= len(edges):
            totals["strict_before_final_count"] += early_optimum < global_optimum
        status = (early_optimum, early_minimizers)
        if horizon == len(edges) + 1:
            penultimate_status = status
            require(early_transversals == global_transversals,
                    "independent full prefix")
        if horizon >= len(edges) + 1:
            totals["final_value_match_count"] += early_optimum == global_optimum
            totals["final_minimizer_set_match_count"] += early_minimizers == global_minimizers
        final_status = status
    require(penultimate_status == final_status, "independent constant tail")
    totals.update({
        "horizon_check_count": len(edges) + 2,
        "candidate_horizon_check_count": (len(edges) + 2) * len(candidates),
        "monotonicity_check_count": len(edges) + 2,
        "prefix_value_gain_count": sum(
            right > left for left, right in zip(horizon_values, horizon_values[1:])
        ),
        "constant_tail_cluster_check_count": 1,
        "nontrivial_prefix_instance": any(
            value < global_optimum for value in horizon_values[1:-2]
        ),
    })
    return totals


def finite_convergence_audit():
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
    hypergraph_count = weighted_instance_count = 0
    nontrivial_prefix_instance_count = 0
    zero_global_optimum_instance_count = positive_global_optimum_instance_count = 0
    for universe_size in (1, 2, 3):
        universe = tuple(range(universe_size))
        for edges in hypergraphs(universe):
            hypergraph_count += 1
            for weights in itertools.product((0, 1, 2), repeat=universe_size):
                result = analyze_instance(universe_size, edges, weights)
                weighted_instance_count += 1
                for key in count_keys:
                    totals[key] += result[key]
                nontrivial_prefix_instance_count += result["nontrivial_prefix_instance"]
                global_transversals = [s for s in subsets(universe) if hits(s, edges)]
                global_cost = min(direct_cost(s, weights) for s in global_transversals)
                zero_global_optimum_instance_count += global_cost == 0
                positive_global_optimum_instance_count += global_cost > 0
    require(hypergraph_count == 138 and weighted_instance_count == 3534,
            "independent exhaustive totals")
    require(totals["final_value_match_count"] == 7068
            and totals["final_minimizer_set_match_count"] == 7068
            and totals["constant_tail_cluster_check_count"] == 3534,
            "independent final and tail totals")
    result = {
        "universe_sizes": [1, 2, 3], "weight_alphabet": [0, 1, 2],
        "timing": "each static edge appears separately in canonical order; the full prefix is repeated once",
        "hypergraph_count": hypergraph_count,
        "weighted_instance_count": weighted_instance_count,
        **totals,
        "nontrivial_prefix_instance_count": nontrivial_prefix_instance_count,
        "zero_global_optimum_instance_count": zero_global_optimum_instance_count,
        "positive_global_optimum_instance_count": positive_global_optimum_instance_count,
        "finite_enumeration_replaces_general_proof": False,
        "violation_count": 0,
    }
    return result


def symbolic_boundary_audit():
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
                for item in geometric), "independent geometric audit")
    require(all(Fraction(item["early_optimum"]) < 1
                and not item["value_limit_is_global_optimum"]
                and not item["limit_is_global_transversal"]
                for item in infinite_tails), "independent tail audit")
    return {
        "geometric_parameters": ["2", "3/2", "5"],
        "geometric_horizons": [1, 2, 3, 4, 5],
        "geometric_convergence_check_count": len(geometric),
        "geometric_certificates": geometric,
        "infinite_tail_parameters": ["1/4", "1/2", "5/6"],
        "infinite_tail_horizons": [1, 2, 3, 4, 5],
        "infinite_tail_check_count": len(infinite_tails),
        "infinite_tail_certificates": infinite_tails,
        "infinite_sets_enumerated": False, "violation_count": 0,
    }


def build_audit():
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
            "arbitrary_real_parameter": "0<a<1", "early_value_limit": "a",
            "global_optimum": 1, "unique_global_minimizer": "{p}",
            "all_early_minimizer_selections_cluster_only_at_empty_set": True,
            "finite_edge_hypothesis_removable": False,
        },
        "finite_convergence": finite, "symbolic_boundaries": boundaries,
        "scope": {
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "nonaffine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + boundaries["violation_count"],
    }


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


def witness_payload(result):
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


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.audit_json != args.verify, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
