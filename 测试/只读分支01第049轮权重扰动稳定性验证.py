"""Independent standard-library verifier for branch 01 round 049.

No project module is imported.  Only --verify reads a repository file.
"""
import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-weight-perturbation-stability.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "4ad4917d654254053a4f73e58a301ad39afede1f77b0ee4f16659659e0af8479"


class VerificationError(RuntimeError):
    pass


def require(condition, detail):
    if not condition:
        raise VerificationError(detail)


def subsets(universe):
    """Independent bit-product power-set enumeration."""
    return tuple(
        tuple(vertex for vertex, bit in zip(universe, bits) if bit)
        for bits in itertools.product((0, 1), repeat=len(universe))
    )


def hypergraphs(universe):
    """Independent bit-product enumeration of all edge families."""
    edges = subsets(universe)[1:]
    return tuple(
        tuple(edge for edge, bit in zip(edges, bits) if bit)
        for bits in itertools.product((0, 1), repeat=len(edges))
    )


def direct_cost(selected, weights):
    return sum((weights[vertex] for vertex in selected), 0)


def hits(selected, edges):
    return all(any(vertex in selected for vertex in edge) for edge in edges)


def optimize(candidates, edges, weights):
    """Independent direct minimum and exact minimizer extraction."""
    values = [(s, direct_cost(s, weights)) for s in candidates if hits(s, edges)]
    value = min(cost for _, cost in values)
    return value, tuple(s for s, cost in values if cost == value)


def common_point_approximant_certificate(epsilon, pair_count):
    """Independently derive min(1,N*epsilon) and its minimizer cases."""
    epsilon = Fraction(epsilon)
    require(0 < epsilon < 1 and pair_count >= 1,
            ("finite common-point input", epsilon, pair_count))
    left = pair_count * epsilon
    value = min(Fraction(1), left)
    rule = ("the all-left set only" if left < 1 else
            "the singleton {p} only" if left > 1 else
            "both {p} and the all-left set")
    require(value <= left, "independent finite ell-one bound")
    return {
        "epsilon": str(epsilon), "pair_count": pair_count,
        "base_value": "0", "perturbed_value": str(value),
        "ell_one_difference": str(left), "sup_norm_difference": str(epsilon),
        "base_unique_minimizer": "all left vertices",
        "perturbed_minimizer_rule": rule,
        "finite_value_change": str(value), "lipschitz_bound_holds": True,
        "lipschitz_bound_is_equality": value == left, "edges_are_finite": True,
    }


def infinite_sup_norm_certificate(epsilon):
    """Symbolic infinite-support certificate; no infinite enumeration."""
    epsilon = Fraction(epsilon)
    require(0 < epsilon < 1, ("infinite common-point input", epsilon))
    return {
        "epsilon": str(epsilon), "base_value": "0", "perturbed_value": "1",
        "base_unique_minimizer": "A={a_n:n in N_0}",
        "perturbed_unique_minimizer": "{p}",
        "sup_norm_difference": str(epsilon), "ell_one_difference": "infinity",
        "uniform_weight_convergence_value_convergence": False,
        "perturbed_minimizers_converge_to_base_minimizer": False,
        "all_edges_have_size_two": True, "both_values_attained": True,
        "mechanism": "the all-left base minimizer has infinite support and perturbed cost infinity",
    }


def finite_weight_perturbation_audit():
    ordered_weight_pair_count = candidate_value_evaluation_count = 0
    monotonicity_check_count = lipschitz_equality_count = 0
    superadditivity_equality_count = superadditivity_strict_count = 0
    nontrivial_perturbation_pair_count = optimal_set_change_count = 0
    linear_path_eventual_minimizer_count = linear_path_threshold_max = 0
    hypergraph_count = 0
    for universe_size in (1, 2, 3):
        universe = tuple(range(universe_size))
        candidates = subsets(universe)
        vectors = tuple(itertools.product((0, 1, 2), repeat=universe_size))
        for edges in hypergraphs(universe):
            hypergraph_count += 1
            for weights in vectors:
                for direction in vectors:
                    ordered_weight_pair_count += 1
                    value, minimizers = optimize(candidates, edges, weights)
                    other_value, other_minimizers = optimize(candidates, edges, direction)
                    summed_value, _ = optimize(
                        candidates, edges, tuple(a + b for a, b in zip(weights, direction))
                    )
                    candidate_value_evaluation_count += 3 * len(candidates)
                    difference = sum(abs(a - b) for a, b in zip(weights, direction))
                    require(abs(other_value - value) <= difference,
                            "independent ell-one Lipschitz")
                    require(summed_value >= value + other_value,
                            "independent concavity")
                    lipschitz_equality_count += abs(other_value - value) == difference
                    superadditivity_equality_count += summed_value == value + other_value
                    superadditivity_strict_count += summed_value > value + other_value
                    nontrivial_perturbation_pair_count += difference > 0
                    optimal_set_change_count += minimizers != other_minimizers
                    if all(a <= b for a, b in zip(weights, direction)):
                        monotonicity_check_count += 1
                        require(value <= other_value, "independent monotonicity")
                    # Both-sided bounds hold for independently chosen minimizers.
                    require(direct_cost(minimizers[0], direction) <= value + difference,
                            "independent first cost bound")
                    require(direct_cost(other_minimizers[0], weights)
                            <= other_value + difference, "independent second cost bound")
                    floor = min(direct_cost(s, direction) for s in minimizers)
                    eventual = tuple(s for s in minimizers
                                     if direct_cost(s, direction) == floor)
                    threshold = floor + 1
                    linear_path_threshold_max = max(linear_path_threshold_max, threshold)
                    path = tuple(Fraction(a) + Fraction(b, threshold)
                                 for a, b in zip(weights, direction))
                    _, path_minimizers = optimize(candidates, edges, path)
                    candidate_value_evaluation_count += len(candidates)
                    require(path_minimizers == eventual,
                            "independent linear-path eventual minimizers")
                    linear_path_eventual_minimizer_count += len(eventual)
    require(hypergraph_count == 138 and ordered_weight_pair_count == 93978,
            "independent exhaustive totals")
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
        "finite_enumeration_replaces_general_proof": False, "violation_count": 0,
    }


def symbolic_boundary_audit():
    parameters = tuple(map(Fraction, ("1/8", "1/4", "1/2", "3/4", "5/6")))
    finite = [common_point_approximant_certificate(epsilon, pair_count)
              for epsilon in parameters for pair_count in range(1, 6)]
    infinite = [infinite_sup_norm_certificate(epsilon) for epsilon in parameters]
    require(all(item["lipschitz_bound_holds"] for item in finite),
            "independent finite common-point bounds")
    require(all(not item["uniform_weight_convergence_value_convergence"]
                and not item["perturbed_minimizers_converge_to_base_minimizer"]
                and item["both_values_attained"] for item in infinite),
            "independent infinite boundary")
    return {
        "epsilon_parameters": [str(value) for value in parameters],
        "finite_pair_counts": [1, 2, 3, 4, 5],
        "finite_common_point_check_count": len(finite),
        "finite_common_point_certificates": finite,
        "infinite_common_point_check_count": len(infinite),
        "infinite_common_point_certificates": infinite,
        "infinite_sets_enumerated": False, "violation_count": 0,
    }


def build_audit():
    finite = finite_weight_perturbation_audit()
    boundaries = symbolic_boundary_audit()
    return {
        "ell_one_weight_stability": {
            "arbitrary_nonempty_ground_set": True,
            "fixed_arbitrary_finite_edge_hypergraph": True,
            "arbitrary_nonnegative_real_weights": True,
            "finite_base_global_infimum_assumed": True,
            "value_function_monotone": True, "value_function_concave": True,
            "global_lipschitz_constant": 1,
            "perturbed_finite_value_and_attainment_follow": True,
            "optimal_values_converge_under_ell_one_convergence": True,
            "every_cluster_point_of_optimal_solutions_is_optimal_for_limit_weights": True,
            "optimal_solutions_necessarily_converge": False,
            "uniform_weight_convergence_suffices": False,
        },
        "uniform_norm_boundary": {
            "arbitrary_real_epsilon": "0<epsilon<1", "all_edges_are_pairs": True,
            "base_optimum": 0, "perturbed_optimum": 1,
            "sup_norm_difference": "epsilon", "ell_one_difference": "infinity",
            "finite_N_approximant_optimum": "min(1,N*epsilon)",
            "both_infinite_models_have_unique_attained_minimizers": True,
        },
        "finite_perturbation_audit": finite, "symbolic_boundaries": boundaries,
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


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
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
