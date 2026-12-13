"""Branch 01 round 049: weight-perturbation stability of optimal transversals.

General proofs are in the theorem document.  Exact certificates are constructed
without target fitting.  All exhaustive finite enumerations are audit-only.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-weight-perturbation-stability.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "4ad4917d654254053a4f73e58a301ad39afede1f77b0ee4f16659659e0af8479"

Subset = tuple[int, ...]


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
    return tuple(candidate for size in range(len(universe) + 1)
                 for candidate in itertools.combinations(universe, size))


def hypergraphs(universe: Subset) -> tuple[tuple[Subset, ...], ...]:
    """Audit-only enumeration of every static finite-edge hypergraph."""
    edges = subsets(universe)[1:]
    return tuple(family for size in range(len(edges) + 1)
                 for family in itertools.combinations(edges, size))


def direct_cost(selected: Subset, weights) -> object:
    return sum((weights[vertex] for vertex in selected), 0)


def hits(selected: Subset, edges: tuple[Subset, ...]) -> bool:
    return all(set(selected).intersection(edge) for edge in edges)


def value_and_minimizers(candidates, edges, weights):
    """Audit-only direct optimization over a finite candidate list."""
    transversals = tuple(s for s in candidates if hits(s, edges))
    value = min(direct_cost(s, weights) for s in transversals)
    minimizers = tuple(s for s in transversals
                       if direct_cost(s, weights) == value)
    return value, minimizers


def common_point_approximant_certificate(
        epsilon: Fraction, pair_count: int) -> dict:
    """Finite N-pair approximant of the common-point uniform-norm boundary."""
    epsilon = Fraction(epsilon)
    require(0 < epsilon < 1, ("common-point epsilon", epsilon))
    require(pair_count >= 1, ("finite pair count", pair_count))
    all_left_cost = pair_count * epsilon
    perturbed_value = min(Fraction(1), all_left_cost)
    if all_left_cost < 1:
        minimizer_rule = "the all-left set only"
    elif all_left_cost > 1:
        minimizer_rule = "the singleton {p} only"
    else:
        minimizer_rule = "both {p} and the all-left set"
    require(perturbed_value <= all_left_cost, "finite ell-one Lipschitz bound")
    return {
        "epsilon": str(epsilon), "pair_count": pair_count,
        "base_value": "0", "perturbed_value": str(perturbed_value),
        "ell_one_difference": str(all_left_cost),
        "sup_norm_difference": str(epsilon),
        "base_unique_minimizer": "all left vertices",
        "perturbed_minimizer_rule": minimizer_rule,
        "finite_value_change": str(perturbed_value),
        "lipschitz_bound_holds": True,
        "lipschitz_bound_is_equality": perturbed_value == all_left_cost,
        "edges_are_finite": True,
    }


def infinite_sup_norm_certificate(epsilon: Fraction) -> dict:
    """Symbolic certificate for infinitely many disjoint pairs sharing p."""
    epsilon = Fraction(epsilon)
    require(0 < epsilon < 1, ("infinite-pair epsilon", epsilon))
    return {
        "epsilon": str(epsilon),
        "base_value": "0", "perturbed_value": "1",
        "base_unique_minimizer": "A={a_n:n in N_0}",
        "perturbed_unique_minimizer": "{p}",
        "sup_norm_difference": str(epsilon),
        "ell_one_difference": "infinity",
        "uniform_weight_convergence_value_convergence": False,
        "perturbed_minimizers_converge_to_base_minimizer": False,
        "all_edges_have_size_two": True,
        "both_values_attained": True,
        "mechanism": "the all-left base minimizer has infinite support and perturbed cost infinity",
    }


def finite_weight_perturbation_audit() -> dict:
    """Exhaust all ordered weight pairs on sizes 1,2,3; not the general proof."""
    ordered_weight_pair_count = 0
    candidate_value_evaluation_count = 0
    monotonicity_check_count = 0
    lipschitz_equality_count = 0
    superadditivity_equality_count = 0
    superadditivity_strict_count = 0
    nontrivial_perturbation_pair_count = 0
    optimal_set_change_count = 0
    linear_path_eventual_minimizer_count = 0
    linear_path_threshold_max = 0
    hypergraph_count = 0

    for universe_size in (1, 2, 3):
        universe = tuple(range(universe_size))
        candidates = subsets(universe)
        weight_vectors = tuple(itertools.product((0, 1, 2), repeat=universe_size))
        for edges in hypergraphs(universe):
            hypergraph_count += 1
            for weights in weight_vectors:
                for direction in weight_vectors:
                    ordered_weight_pair_count += 1
                    value, minimizers = value_and_minimizers(candidates, edges, weights)
                    other_value, other_minimizers = value_and_minimizers(
                        candidates, edges, direction
                    )
                    summed = tuple(a + b for a, b in zip(weights, direction))
                    summed_value, _ = value_and_minimizers(candidates, edges, summed)
                    candidate_value_evaluation_count += 3 * len(candidates)

                    difference = sum(abs(a - b) for a, b in zip(weights, direction))
                    require(abs(other_value - value) <= difference,
                            "ell-one Lipschitz inequality")
                    require(summed_value >= value + other_value,
                            "concavity as superadditivity")
                    lipschitz_equality_count += abs(other_value - value) == difference
                    superadditivity_equality_count += summed_value == value + other_value
                    superadditivity_strict_count += summed_value > value + other_value
                    nontrivial_perturbation_pair_count += difference > 0
                    optimal_set_change_count += minimizers != other_minimizers

                    if all(a <= b for a, b in zip(weights, direction)):
                        monotonicity_check_count += 1
                        require(value <= other_value, "monotone value functional")

                    # A finite exact audit of w^k=w+direction/k.  If c is the
                    # least direction cost among base minimizers, k>c excludes
                    # every base-nonoptimal integer-cost candidate.
                    first = minimizers[0]
                    second = other_minimizers[0]
                    require(direct_cost(first, direction) <= value + difference,
                            "first two-sided optimal cost bound")
                    require(direct_cost(second, weights) <= other_value + difference,
                            "second two-sided optimal cost bound")
                    direction_floor = min(direct_cost(s, direction) for s in minimizers)
                    eventual = tuple(s for s in minimizers
                                     if direct_cost(s, direction) == direction_floor)
                    threshold = direction_floor + 1
                    linear_path_threshold_max = max(linear_path_threshold_max, threshold)
                    path_weights = tuple(
                        Fraction(a) + Fraction(b, threshold)
                        for a, b in zip(weights, direction)
                    )
                    path_value, path_minimizers = value_and_minimizers(
                        candidates, edges, path_weights
                    )
                    candidate_value_evaluation_count += len(candidates)
                    require(path_minimizers == eventual,
                            ("linear path eventual minimizers", path_value))
                    linear_path_eventual_minimizer_count += len(eventual)

    require(hypergraph_count == 138, "all static hypergraphs")
    require(ordered_weight_pair_count == 93978, "all ordered weight pairs")
    return {
        "universe_sizes": [1, 2, 3], "weight_alphabet": [0, 1, 2],
        "hypergraph_count": hypergraph_count,
        "ordered_weight_pair_count": ordered_weight_pair_count,
        "candidate_value_evaluation_count": candidate_value_evaluation_count,
        "lipschitz_check_count": ordered_weight_pair_count,
        "superadditivity_check_count": ordered_weight_pair_count,
        "monotonicity_check_count": monotonicity_check_count,
        "two_sided_optimal_cost_bound_count": 2 * ordered_weight_pair_count,
        "lipschitz_equality_count": lipschitz_equality_count,
        "superadditivity_equality_count": superadditivity_equality_count,
        "superadditivity_strict_count": superadditivity_strict_count,
        "nontrivial_perturbation_pair_count": nontrivial_perturbation_pair_count,
        "optimal_set_change_count": optimal_set_change_count,
        "linear_path_check_count": ordered_weight_pair_count,
        "linear_path_eventual_minimizer_count": linear_path_eventual_minimizer_count,
        "linear_path_threshold_max": linear_path_threshold_max,
        "finite_enumeration_replaces_general_proof": False,
        "violation_count": 0,
    }


def symbolic_boundary_audit() -> dict:
    parameters = tuple(map(Fraction, ("1/8", "1/4", "1/2", "3/4", "5/6")))
    finite = [common_point_approximant_certificate(epsilon, pair_count)
              for epsilon in parameters for pair_count in range(1, 6)]
    infinite = [infinite_sup_norm_certificate(epsilon) for epsilon in parameters]
    require(all(item["lipschitz_bound_holds"] for item in finite),
            "finite common-point ell-one bounds")
    require(all(not item["uniform_weight_convergence_value_convergence"]
                and not item["perturbed_minimizers_converge_to_base_minimizer"]
                and item["both_values_attained"]
                for item in infinite), "infinite common-point boundary")
    return {
        "epsilon_parameters": [str(value) for value in parameters],
        "finite_pair_counts": [1, 2, 3, 4, 5],
        "finite_common_point_check_count": len(finite),
        "finite_common_point_certificates": finite,
        "infinite_common_point_check_count": len(infinite),
        "infinite_common_point_certificates": infinite,
        "infinite_sets_enumerated": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_weight_perturbation_audit()
    boundaries = symbolic_boundary_audit()
    return {
        "ell_one_weight_stability": {
            "arbitrary_nonempty_ground_set": True,
            "fixed_arbitrary_finite_edge_hypergraph": True,
            "arbitrary_nonnegative_real_weights": True,
            "finite_base_global_infimum_assumed": True,
            "value_function_monotone": True,
            "value_function_concave": True,
            "global_lipschitz_constant": 1,
            "perturbed_finite_value_and_attainment_follow": True,
            "optimal_values_converge_under_ell_one_convergence": True,
            "every_cluster_point_of_optimal_solutions_is_optimal_for_limit_weights": True,
            "optimal_solutions_necessarily_converge": False,
            "uniform_weight_convergence_suffices": False,
        },
        "uniform_norm_boundary": {
            "arbitrary_real_epsilon": "0<epsilon<1",
            "all_edges_are_pairs": True,
            "base_optimum": 0,
            "perturbed_optimum": 1,
            "sup_norm_difference": "epsilon",
            "ell_one_difference": "infinity",
            "finite_N_approximant_optimum": "min(1,N*epsilon)",
            "both_infinite_models_have_unique_attained_minimizers": True,
        },
        "finite_perturbation_audit": finite,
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
        "schema": "typeb.branch01.weight-perturbation-stability.witness.v1",
        "round": 49, "claim_ids": ["B01-T139", "B01-T140"],
        "claims": [
            "For a fixed finite-edge hypergraph on an arbitrary nonempty ground set and arbitrary nonnegative real weights with finite base optimum, the optimal value is monotone and concave in the weights and satisfies the global bound |mu(w')-mu(w)|<=||w'-w||_1 whenever the difference is summable. Attainment at the perturbed weights follows. If nonnegative weights converge to the base weights in ell-one, optimal values converge and every cluster point of every selection of perturbed optimal transversals is optimal for the limit weights; convergence of the minimizers themselves is not asserted.",
            "For arbitrary real 0<epsilon<1, disjoint pairs E_n={p,a_n} with w(p)=1, w(a_n)=0 and perturbed weights w_epsilon(p)=1, w_epsilon(a_n)=epsilon have sup-norm difference epsilon but optimal values 0 and 1. The respective unique minimizers are the infinite all-left set A and {p}; as epsilon tends to zero uniformly, the perturbed minimizers converge to {p}, which is not optimal at the base weights. Finite N-pair approximants have value min(1,N*epsilon), so the ell-one bound remains valid and the infinite-support mechanism is exact.",
        ],
        "main_module": "src/typeb/transport/branch01_weight_perturbation_stability.py",
        "independent_verifier": "测试/只读分支01第049轮权重扰动稳定性验证.py",
        "theorem": "文档/分支01/定理/有限边横超最优值的权重扰动稳定性.md",
        "previous_round_witness": "见证/运输/branch01-transversal-value-convergence.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only exact finite-N and infinite common-point certificates are constructed. Finite hypergraph, subset, ordered weight-pair, and linear-path enumeration is separately named audit code. No saved target, solver, witness fitting, or coefficient search is used; the general theorem covers arbitrary ground sets and summable weight differences.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.weight-perturbation-stability.witness.v1",
            "schema")
    require(payload["round"] == 49
            and payload["claim_ids"] == ["B01-T139", "B01-T140"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 49, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "ordered_weight_pair_count": payload["result"]["finite_perturbation_audit"][
            "ordered_weight_pair_count"],
        "infinite_common_point_check_count": payload["result"]["symbolic_boundaries"][
            "infinite_common_point_check_count"],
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
