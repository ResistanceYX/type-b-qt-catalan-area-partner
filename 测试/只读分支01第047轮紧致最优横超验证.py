"""Independent stdlib replay for round 47; no project-module import."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-compact-optimal-transversal.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "3ab9aed05ab11116dd177453b25555a72ce14300b85c797ef9c70a3d2f6172c8"
)


class VerificationError(RuntimeError):
    pass


def require(condition, detail):
    if not condition:
        raise VerificationError(detail)


def subsets(universe):
    """Size-ordered combinations independently enumerate the power set."""
    return tuple(
        candidate
        for size in range(len(universe) + 1)
        for candidate in itertools.combinations(universe, size)
    )


def hypergraphs(universe):
    """Combinations of edges independently enumerate all static hypergraphs."""
    edges = subsets(universe)[1:]
    return tuple(
        family
        for size in range(len(edges) + 1)
        for family in itertools.combinations(edges, size)
    )


def direct_cost(selected, weights):
    """Direct additive weights, without the main module's cost function."""
    return sum((weights[v] for v in selected), 0)


def transversal(selected, edges):
    return all(any(v in selected for v in edge) for edge in edges)


def zero_expansion(minimal, zero_subset, weights):
    require(all(weights[v] == 0 for v in zero_subset),
            ("positive expansion", zero_subset))
    return tuple(sorted(set(minimal) | set(zero_subset)))


def excess_certificate(selected, minimal, weights):
    require(set(minimal) <= set(selected), ("containment", selected, minimal))
    require(direct_cost(selected, weights) == direct_cost(minimal, weights),
            ("equal cost", selected, minimal))
    excess = tuple(v for v in selected if v not in minimal)
    require(all(weights[v] == 0 for v in excess), ("positive excess", excess))
    return excess


def zero_closure(minimal_minimizers, zero_vertices, weights):
    """Independent size-ordered zero-subset expansion."""
    expansions = set()
    for minimal in minimal_minimizers:
        for size in range(len(zero_vertices) + 1):
            for zero_subset in itertools.combinations(zero_vertices, size):
                expansions.add(zero_expansion(minimal, zero_subset, weights))
    return expansions


def geometric_pair(q, horizon):
    q = Fraction(q)
    require(q > 1 and type(horizon) is int and horizon >= 1, (q, horizon))
    optimum = q / (q - 1)
    # Independently use the finite geometric closed form, then audit its sum.
    early = (1 - q ** (-horizon)) / (1 - 1 / q)
    explicit_sum = sum((q ** (-n) for n in range(horizon)), Fraction(0))
    tail = q ** (1 - horizon) / (q - 1)
    require(early == explicit_sum and early + tail == optimum,
            ("geometric identity", q, horizon))
    require(0 < tail and early < optimum, ("strict tail", tail))
    require(all(q ** (-n) < 2 * q ** (-n) for n in range(horizon)),
            "left choice strictly cheaper")
    return {
        "q": str(q), "horizon": horizon,
        "global_optimum": str(optimum), "early_optimum": str(early),
        "remaining_tail": str(tail),
        "early_witness_first_blocking_time": horizon,
        "global_minimum_attained_by_all_left_choices": True,
        "global_minimizer_unique": True, "essential_basis_finite": False,
        "value_horizon": "infinity", "optimal_level_horizon": "infinity",
        "full_horizon": "infinity",
    }


def infinite_edge(q, index):
    q = Fraction(q)
    require(q > 1 and type(index) is int and index >= 0, (q, index))
    cost = 1 / q ** (index + 1)
    following = 1 / q ** (index + 2)
    require(cost > following > 0 and following * q == cost,
            ("positive geometric sequence", cost, following))
    return {
        "q": str(q), "index": index, "singleton_cost": str(cost),
        "next_singleton_cost": str(following), "global_infimum": "0",
        "global_minimum_attained": False, "edge_finite": False,
        "all_transversals_nonempty": True,
    }


def sorted_subsets(values):
    return [list(s) for s in sorted(values, key=lambda s: (len(s), s))]


def analyze(universe, edges, weights):
    candidates = subsets(universe)
    transversals = {s for s in candidates if transversal(s, edges)}
    costs = {s: direct_cost(s, weights) for s in transversals}
    optimum = min(costs.values())
    minimizers = {s for s in transversals if costs[s] == optimum}
    minimal_transversals = {
        s for s in transversals
        if all(not transversal(tuple(v for v in s if v != x), edges) for x in s)
    }
    minimal_minimizers = tuple(sorted(
        (s for s in minimal_transversals if costs[s] == optimum),
        key=lambda s: (len(s), s)))
    zeros = tuple(v for v in universe if weights[v] == 0)
    closure = zero_closure(minimal_minimizers, zeros, weights)
    require(closure == minimizers, ("optimal zero closure", closure, minimizers))
    for selected in minimizers:
        witnesses = [m for m in minimal_minimizers if set(m) <= set(selected)]
        require(witnesses, ("missing minimal optimal", selected))
        excess_certificate(selected, witnesses[0], weights)
    return {
        "optimum": optimum, "transversals": transversals,
        "minimizers": minimizers, "minimal_transversals": minimal_transversals,
        "minimal_minimizers": minimal_minimizers, "closure": closure,
        "zero_vertices": zeros,
    }


def finite_audit():
    hypergraph_count = weighted_instance_count = subset_membership_checks = 0
    transversal_count = optimal_set_checks = optimal_witness_checks = 0
    closure_candidate_count = minimal_transversal_count = minimal_minimizer_count = 0
    zero_optimum_instances = positive_optimum_instances = 0
    multiple_minimizer_instances = multiple_minimal_minimizer_instances = 0
    nontrivial_zero_expansion_instances = positive_weight_excess_rejections = 0
    examples = {}
    for size in (1, 2, 3):
        universe = tuple(range(size))
        for edges in hypergraphs(universe):
            hypergraph_count += 1
            for weights in itertools.product((0, 1, 2), repeat=size):
                weighted_instance_count += 1
                subset_membership_checks += len(subsets(universe))
                result = analyze(universe, edges, weights)
                transversal_count += len(result["transversals"])
                optimal_set_checks += 1
                optimal_witness_checks += len(result["minimizers"])
                closure_candidate_count += len(result["closure"])
                minimal_transversal_count += len(result["minimal_transversals"])
                minimal_minimizer_count += len(result["minimal_minimizers"])
                zero_optimum_instances += result["optimum"] == 0
                positive_optimum_instances += result["optimum"] > 0
                multiple_minimizer_instances += len(result["minimizers"]) > 1
                multiple_minimal_minimizer_instances += (
                    len(result["minimal_minimizers"]) > 1)
                nontrivial_zero_expansion_instances += (
                    len(result["minimal_minimizers"]) == 1
                    and any(selected != result["minimal_minimizers"][0]
                            for selected in result["minimizers"])
                )
                if (size, edges, weights) == (2, (), (0, 0)):
                    examples["empty_hypergraph_zero_weights"] = {
                        "global_optimum": result["optimum"],
                        "minimal_minimizers": sorted_subsets(result["minimal_minimizers"]),
                        "global_minimizers": sorted_subsets(result["minimizers"]),
                    }
                if (size, edges, weights) == (2, ((0, 1),), (1, 1)):
                    examples["positive_weights_no_zero_expansion"] = {
                        "global_optimum": result["optimum"],
                        "minimal_minimizers": sorted_subsets(result["minimal_minimizers"]),
                        "global_minimizers": sorted_subsets(result["minimizers"]),
                    }
    try:
        zero_expansion((0,), (1,), (1, 1))
    except VerificationError:
        positive_weight_excess_rejections += 1
    require(positive_weight_excess_rejections == 1, "positive expansion rejection")
    require(optimal_set_checks == weighted_instance_count, "all optimal sets")
    require(zero_optimum_instances + positive_optimum_instances
            == weighted_instance_count, "sign partition")
    return {
        "universe_sizes": [1, 2, 3], "weights_audited": [0, 1, 2],
        "hypergraph_count": hypergraph_count,
        "weighted_instance_count": weighted_instance_count,
        "subset_membership_checks": subset_membership_checks,
        "transversal_count": transversal_count,
        "optimal_set_checks": optimal_set_checks,
        "optimal_witness_checks": optimal_witness_checks,
        "closure_candidate_count": closure_candidate_count,
        "minimal_transversal_count": minimal_transversal_count,
        "minimal_minimizer_count": minimal_minimizer_count,
        "zero_optimum_instances": zero_optimum_instances,
        "positive_optimum_instances": positive_optimum_instances,
        "multiple_minimizer_instances": multiple_minimizer_instances,
        "multiple_minimal_minimizer_instances": multiple_minimal_minimizer_instances,
        "nontrivial_zero_expansion_instances": nontrivial_zero_expansion_instances,
        "positive_weight_excess_rejections": positive_weight_excess_rejections,
        "examples": examples,
        "finite_audits_replace_arbitrary_ground_set_proof": False,
        "violation_count": 0,
    }


def geometric_audit():
    pairs = [geometric_pair(q, horizon)
             for q in (Fraction(2), Fraction(3, 2), Fraction(5))
             for horizon in range(1, 6)]
    infinite = [infinite_edge(q, index)
                for q in (Fraction(2), Fraction(3, 2), Fraction(5))
                for index in range(5)]
    return {
        "arbitrary_parameter": "real q>1",
        "pair_model_global_optimum_formula": "q/(q-1)",
        "pair_model_early_optimum_formula": "sum_{n=0}^{T-1}q^(-n)",
        "pair_model_tail_formula": "q^(1-T)/(q-1)",
        "pair_model_checks": len(pairs), "pair_models": pairs,
        "infinite_edge_infimum_formula": "0",
        "infinite_edge_singleton_cost_formula": "q^(-(n+1))",
        "infinite_edge_checks": len(infinite), "infinite_edge_models": infinite,
        "infinite_sets_enumerated": False,
        "attainment_implies_finite_stabilization": False,
        "finite_edge_hypothesis_removable": False,
    }


def build_audit():
    return {
        "finite_optimal_structure": finite_audit(),
        "geometric_boundaries": geometric_audit(),
        "scope": {
            "arbitrary_nonempty_ground_set": True,
            "arbitrary_nonempty_finite_edges": True,
            "arbitrary_nonnegative_real_weights": True,
            "finite_global_infimum_implies_attainment": True,
            "finite_essential_basis_required_for_attainment": False,
            "optimal_set_is_zero_weight_expansion_of_minimal_minimizers": True,
            "round046_attainment_hypothesis_is_redundant_for_finite_edges": True,
            "compactness_argument_is_constructive_algorithm": False,
            "finite_audits_replace_general_proofs": False,
            "arbitrary_infinite_coefficient_sequence_algorithm_claimed": False,
            "non_affine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": 0,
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
        "schema": "typeb.branch01.compact-optimal-transversal.witness.v1",
        "round": 47, "claim_ids": ["B01-T135", "B01-T136"],
        "claims": [
            "For every hypergraph on an arbitrary nonempty ground set whose edges are nonempty and finite, with arbitrary nonnegative real additive weights and finite global infimum mu, the global minimum is attained. Compactness of the product space, closedness of each finite-edge hitting constraint, and lower semicontinuity of the nonnegative sum give attainment without a finite essential basis. Every optimal transversal contains an inclusion-minimal optimal transversal, all excess vertices have zero weight, and conversely arbitrary zero-weight expansions of minimal optimal transversals give exactly the global optimal set. Thus the separate attainment hypothesis in round 46 is redundant for finite edges.",
            "For arbitrary real q>1, disjoint edges {a_n,b_n} revealed at time n with weights q^(-n),2q^(-n) have attained unique global optimum q/(q-1) but infinite essential basis and infinite value, optimal-level, and full horizons; the initial left segment through T-1 has first blocking time T. With the single infinite edge N_0 and singleton costs q^(-(n+1)), the global infimum is zero but is not attained, so finite edges are indispensable. These are existence and boundary results, not algorithms for arbitrary infinite coefficient sequences.",
        ],
        "main_module": "src/typeb/transport/branch01_compact_optimal_transversal.py",
        "independent_verifier": "测试/只读分支01第047轮紧致最优横超验证.py",
        "theorem": "文档/分支01/定理/有限边横超的紧致达到性与零权扩张.md",
        "previous_round_witness": "见证/运输/branch01-weighted-optimum-horizon.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only explicit zero-weight expansions, equal-cost excess certificates, and exact geometric-sum certificates are constructed. Finite hypergraph, subset, and weight enumeration is separately named audit code. No saved target, solver, witness fitting, or coefficient search is used; compactness gives existence, not a uniform algorithm.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.compact-optimal-transversal.witness.v1",
            "schema")
    require(payload["round"] == 47
            and payload["claim_ids"] == ["B01-T135", "B01-T136"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 47, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "weighted_instance_count": payload["result"][
            "finite_optimal_structure"]["weighted_instance_count"],
        "geometric_pair_model_count": payload["result"][
            "geometric_boundaries"]["pair_model_checks"],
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
