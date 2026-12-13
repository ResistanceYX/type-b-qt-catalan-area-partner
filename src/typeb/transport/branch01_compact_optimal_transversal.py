"""Round 47: compact attainment and zero-weight optimal transversals.

The proof-level constructions consume explicit certificates.  Exhaustive finite
hypergraphs and weight vectors occur only in separately named audit functions.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-compact-optimal-transversal.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-weighted-optimum-horizon.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "3ab9aed05ab11116dd177453b25555a72ce14300b85c797ef9c70a3d2f6172c8"
)

Subset = tuple[int, ...]
Weights = tuple[int, ...]


class VerificationError(RuntimeError):
    pass


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise VerificationError(detail)


def normalized_subset(selected: Subset) -> bool:
    return tuple(sorted(set(selected))) == selected


def additive_cost(selected: Subset, weights: Weights) -> int:
    require(normalized_subset(selected), ("unsorted subset", selected))
    require(all(0 <= vertex < len(weights) for vertex in selected),
            ("vertex outside weight interface", selected))
    return sum(weights[vertex] for vertex in selected)


def hits_all(selected: Subset, edges: tuple[Subset, ...]) -> bool:
    chosen = set(selected)
    return all(chosen.intersection(edge) for edge in edges)


def zero_weight_expansion(
        minimal: Subset, zero_subset: Subset, weights: Weights) -> Subset:
    """Add only explicitly certified zero-weight vertices to a minimizer."""
    require(normalized_subset(minimal), ("minimal subset", minimal))
    require(normalized_subset(zero_subset), ("zero subset", zero_subset))
    require(all(weights[vertex] == 0 for vertex in zero_subset),
            ("positive-weight expansion", zero_subset))
    return tuple(sorted(set(minimal).union(zero_subset)))


def optimal_excess_certificate(
        selected: Subset, minimal: Subset, weights: Weights) -> dict:
    """Check that equal-cost excess over a supplied minimal witness is zero-weight."""
    require(normalized_subset(selected) and normalized_subset(minimal),
            ("normalized optimal excess", selected, minimal))
    require(set(minimal).issubset(selected),
            ("minimal witness not contained", selected, minimal))
    selected_cost = additive_cost(selected, weights)
    minimal_cost = additive_cost(minimal, weights)
    require(selected_cost == minimal_cost,
            ("minimal witness has different cost", selected_cost, minimal_cost))
    excess = tuple(vertex for vertex in selected if vertex not in minimal)
    require(all(weights[vertex] == 0 for vertex in excess),
            ("positive optimal excess", excess))
    return {
        "selected": list(selected), "minimal": list(minimal),
        "excess": list(excess), "cost": selected_cost,
        "all_excess_vertices_have_zero_weight": True,
    }


def zero_weight_closure(
        minimal_minimizers: tuple[Subset, ...], zero_vertices: Subset,
        weights: Weights) -> tuple[Subset, ...]:
    """Evaluate the proved zero-weight expansion formula on explicit finite input."""
    require(normalized_subset(zero_vertices), ("zero vertices", zero_vertices))
    require(all(weights[vertex] == 0 for vertex in zero_vertices),
            ("nonzero vertex in zero interface", zero_vertices))
    expansions = {
        zero_weight_expansion(
            minimal,
            tuple(zero_vertices[index] for index in range(len(zero_vertices))
                  if mask & (1 << index)),
            weights,
        )
        for minimal in minimal_minimizers
        for mask in range(1 << len(zero_vertices))
    }
    return tuple(sorted(expansions, key=lambda item: (len(item), item)))


def geometric_pair_certificate(q: Fraction, horizon: int) -> dict:
    """Exact rational-instance certificate for the arbitrary-real-q boundary family."""
    q = Fraction(q)
    require(q > 1, ("q must exceed one", q))
    require(type(horizon) is int and horizon >= 1, ("horizon", horizon))
    optimum = q / (q - 1)
    early_optimum = sum((q ** (-index) for index in range(horizon)), Fraction(0))
    tail = q ** (1 - horizon) / (q - 1)
    require(early_optimum + tail == optimum,
            ("geometric split", early_optimum, tail, optimum))
    require(Fraction(0) < tail and early_optimum < optimum,
            ("positive tail", tail))
    require(all(2 * q ** (-index) > q ** (-index)
                for index in range(horizon)),
            ("strict pair penalty", q, horizon))
    return {
        "q": str(q), "horizon": horizon,
        "global_optimum": str(optimum),
        "early_optimum": str(early_optimum),
        "remaining_tail": str(tail),
        "early_witness_first_blocking_time": horizon,
        "global_minimum_attained_by_all_left_choices": True,
        "global_minimizer_unique": True,
        "essential_basis_finite": False,
        "value_horizon": "infinity",
        "optimal_level_horizon": "infinity",
        "full_horizon": "infinity",
    }


def infinite_edge_geometric_certificate(q: Fraction, index: int) -> dict:
    """Positive geometric singleton costs approach but never attain zero."""
    q = Fraction(q)
    require(q > 1, ("q must exceed one", q))
    require(type(index) is int and index >= 0, ("index", index))
    cost = q ** (-(index + 1))
    next_cost = q ** (-(index + 2))
    require(cost > 0 and next_cost == cost / q < cost,
            ("strictly decreasing positive costs", cost, next_cost))
    return {
        "q": str(q), "index": index, "singleton_cost": str(cost),
        "next_singleton_cost": str(next_cost), "global_infimum": "0",
        "global_minimum_attained": False, "edge_finite": False,
        "all_transversals_nonempty": True,
    }


def bitmask_subsets(universe_size: int) -> tuple[Subset, ...]:
    return tuple(
        tuple(vertex for vertex in range(universe_size) if mask & (1 << vertex))
        for mask in range(1 << universe_size)
    )


def bitmask_hypergraphs(universe_size: int) -> tuple[tuple[Subset, ...], ...]:
    edges = bitmask_subsets(universe_size)[1:]
    return tuple(
        tuple(edges[index] for index in range(len(edges)) if mask & (1 << index))
        for mask in range(1 << len(edges))
    )


def sorted_subsets(subsets: set[Subset]) -> list[list[int]]:
    return [list(item) for item in sorted(subsets, key=lambda value: (len(value), value))]


def finite_model_audit(
        universe_size: int, edges: tuple[Subset, ...], weights: Weights) -> dict:
    """Enumerate one finite target solely to audit the general proof."""
    require(len(weights) == universe_size and all(weight >= 0 for weight in weights),
            ("weights", weights))
    subsets = bitmask_subsets(universe_size)
    transversals = {item for item in subsets if hits_all(item, edges)}
    costs = {item: additive_cost(item, weights) for item in transversals}
    optimum = min(costs.values())
    minimizers = {item for item in transversals if costs[item] == optimum}
    minimal_transversals = {
        item for item in transversals
        if not any(hits_all(tuple(v for v in item if v != vertex), edges)
                   for vertex in item)
    }
    minimal_minimizers = tuple(sorted(
        (item for item in minimal_transversals if costs[item] == optimum),
        key=lambda value: (len(value), value)))
    zero_vertices = tuple(v for v, weight in enumerate(weights) if weight == 0)
    closure = set(zero_weight_closure(minimal_minimizers, zero_vertices, weights))
    require(closure == minimizers, ("zero closure", closure, minimizers))
    for selected in minimizers:
        witnesses = [item for item in minimal_minimizers if set(item).issubset(selected)]
        require(witnesses, ("no minimal optimal witness", selected))
        witness = witnesses[0]
        optimal_excess_certificate(selected, witness, weights)
    return {
        "optimum": optimum,
        "transversals": transversals,
        "minimizers": minimizers,
        "minimal_transversals": minimal_transversals,
        "minimal_minimizers": minimal_minimizers,
        "closure": closure,
        "zero_vertices": zero_vertices,
    }


def finite_optimal_structure_audit() -> dict:
    """Exhaustive finite targets; not used to construct the arbitrary-set proof."""
    hypergraph_count = 0
    weighted_instance_count = 0
    subset_membership_checks = 0
    transversal_count = 0
    optimal_set_checks = 0
    optimal_witness_checks = 0
    closure_candidate_count = 0
    minimal_transversal_count = 0
    minimal_minimizer_count = 0
    zero_optimum_instances = 0
    positive_optimum_instances = 0
    multiple_minimizer_instances = 0
    multiple_minimal_minimizer_instances = 0
    nontrivial_zero_expansion_instances = 0
    positive_weight_excess_rejections = 0
    examples = {}
    for universe_size in (1, 2, 3):
        for edges in bitmask_hypergraphs(universe_size):
            hypergraph_count += 1
            for weights in itertools.product((0, 1, 2), repeat=universe_size):
                weighted_instance_count += 1
                subset_membership_checks += 2 ** universe_size
                result = finite_model_audit(universe_size, edges, weights)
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
                if (universe_size, edges, weights) == (2, (), (0, 0)):
                    examples["empty_hypergraph_zero_weights"] = {
                        "global_optimum": result["optimum"],
                        "minimal_minimizers": sorted_subsets(
                            result["minimal_minimizers"]),
                        "global_minimizers": sorted_subsets(result["minimizers"]),
                    }
                if (universe_size, edges, weights) == (2, ((0, 1),), (1, 1)):
                    examples["positive_weights_no_zero_expansion"] = {
                        "global_optimum": result["optimum"],
                        "minimal_minimizers": sorted_subsets(
                            result["minimal_minimizers"]),
                        "global_minimizers": sorted_subsets(result["minimizers"]),
                    }
    try:
        zero_weight_expansion((0,), (1,), (1, 1))
    except VerificationError:
        positive_weight_excess_rejections += 1
    require(positive_weight_excess_rejections == 1,
            "positive-weight expansion guard")
    require(optimal_set_checks == weighted_instance_count, "all instances checked")
    require(zero_optimum_instances + positive_optimum_instances
            == weighted_instance_count, "optimum sign partition")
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


def geometric_boundary_audit() -> dict:
    pair_models = [
        geometric_pair_certificate(q, horizon)
        for q in (Fraction(2), Fraction(3, 2), Fraction(5))
        for horizon in range(1, 6)
    ]
    infinite_edge_models = [
        infinite_edge_geometric_certificate(q, index)
        for q in (Fraction(2), Fraction(3, 2), Fraction(5))
        for index in range(5)
    ]
    return {
        "arbitrary_parameter": "real q>1",
        "pair_model_global_optimum_formula": "q/(q-1)",
        "pair_model_early_optimum_formula": "sum_{n=0}^{T-1}q^(-n)",
        "pair_model_tail_formula": "q^(1-T)/(q-1)",
        "pair_model_checks": len(pair_models),
        "pair_models": pair_models,
        "infinite_edge_infimum_formula": "0",
        "infinite_edge_singleton_cost_formula": "q^(-(n+1))",
        "infinite_edge_checks": len(infinite_edge_models),
        "infinite_edge_models": infinite_edge_models,
        "infinite_sets_enumerated": False,
        "attainment_implies_finite_stabilization": False,
        "finite_edge_hypothesis_removable": False,
    }


def build_audit() -> dict:
    return {
        "finite_optimal_structure": finite_optimal_structure_audit(),
        "geometric_boundaries": geometric_boundary_audit(),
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


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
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
