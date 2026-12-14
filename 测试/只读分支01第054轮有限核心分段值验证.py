"""Independent standard-library verification for branch 01 round 054.

Independent bit-product power sets and hypergraphs, direct inclusion-minimal
transversal extraction, set-based zero closures, and closed-form geometric phase
calculations are used.  Normal build_audit reads no repository file.  Only
--verify reads a witness.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-finite-core-piecewise-value.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "8445a5c189685232ea760682aeda36d281f7ba09e3a1743a483dfe1cc13b9c4a"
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


def independent_subsets(size):
    return tuple(tuple(vertex for vertex in range(size) if mask & (1 << vertex))
                 for mask in range(1 << size))


def independent_hypergraphs(size):
    edges = independent_subsets(size)[1:]
    return tuple(tuple(edges[index] for index in range(len(edges))
                       if mask & (1 << index))
                 for mask in range(1 << len(edges)))


def independent_hits(selected, edges):
    chosen = frozenset(selected)
    return all(not chosen.isdisjoint(edge) for edge in edges)


def independent_cost(selected, weights):
    return sum((weights[vertex] for vertex in selected), Fraction(0))


def independent_essential(edges):
    unique = {frozenset(edge) for edge in edges}
    require(all(unique), "empty actual edge")
    return tuple(sorted((tuple(sorted(edge)) for edge in unique
                         if not any(other < edge for other in unique)),
                        key=lambda edge: (len(edge), edge)))


def independent_core_basis(essential, candidates, transversals):
    """Direct proper-subset extraction; no recursive adjoining of edges."""
    support = frozenset(vertex for edge in essential for vertex in edge)
    transversal_set = frozenset(transversals)
    cores = tuple(sorted(
        (candidate for candidate in transversals
         if not any(other in transversal_set
                    and frozenset(other) < frozenset(candidate)
                    for other in candidates)),
        key=lambda edge: (len(edge), edge)))
    require(all(frozenset(core) <= support for core in cores), "finite support")
    require(len(cores) <= comb(len(support), len(support) // 2),
            "Sperner bound")
    # A second membership check uses only the essential basis, not the original
    # possibly redundant hypergraph.
    require(all(independent_hits(core, essential) for core in cores),
            "essential transversal cores")
    return cores


def independent_state(size, edges, weights):
    candidates = independent_subsets(size)
    transversals = tuple(candidate for candidate in candidates
                         if independent_hits(candidate, edges))
    essential = independent_essential(edges)
    cores = independent_core_basis(essential, candidates, transversals)
    costs = {candidate: independent_cost(candidate, weights)
             for candidate in candidates}
    optimum = min(costs[candidate] for candidate in transversals)
    require(optimum == min(costs[core] for core in cores), "finite core value")
    optimal_cores = tuple(core for core in cores if costs[core] == optimum)
    minimizers = tuple(candidate for candidate in transversals
                       if costs[candidate] == optimum)
    zero = tuple(vertex for vertex, weight in enumerate(weights) if weight == 0)
    zero_subsets = independent_subsets(len(zero))
    closure = {tuple(sorted(frozenset(core).union(
        zero[index] for index in choice)))
        for core in optimal_cores for choice in zero_subsets}
    require(frozenset(minimizers) == frozenset(closure), "optimal zero closure")
    for selected in minimizers:
        chosen = frozenset(selected)
        require(any(frozenset(core) <= chosen
                    and all(weights[vertex] == 0 for vertex in chosen - frozenset(core))
                    for core in optimal_cores), "optimal core witness")
    return {
        "candidates": candidates, "transversals": transversals,
        "essential": essential, "cores": cores, "costs": costs,
        "optimum": optimum, "optimal_cores": optimal_cores,
        "minimizers": minimizers, "zero": zero,
    }


def independent_finite_audit():
    counts = {
        "hypergraph_count": 0,
        "empty_essential_basis_hypergraph_count": 0,
        "redundant_edge_hypergraph_count": 0,
        "core_basis_total": 0,
        "maximum_core_basis_size": 0,
        "sperner_bound_check_count": 0,
        "weighted_instance_count": 0,
        "finite_core_value_check_count": 0,
        "optimal_zero_closure_check_count": 0,
        "optimal_core_total": 0,
        "maximum_optimal_core_count": 0,
        "optimal_minimizer_total": 0,
        "direction_pair_count": 0,
        "right_core_minimum_check_count": 0,
        "zero_expansion_maximum_check_count": 0,
        "perturbed_affine_value_check_count": 0,
        "bilateral_direction_count": 0,
        "bilateral_core_maximum_check_count": 0,
        "bilateral_smooth_direction_count": 0,
        "bilateral_kink_direction_count": 0,
        "violation_count": 0,
    }
    for size in (1, 2, 3):
        vectors = tuple(itertools.product((0, 1, 2), repeat=size))
        for edges in independent_hypergraphs(size):
            essential = independent_essential(edges)
            counts["hypergraph_count"] += 1
            counts["empty_essential_basis_hypergraph_count"] += not essential
            counts["redundant_edge_hypergraph_count"] += len(essential) < len(edges)
            # Extract the basis once here as well as inside each weighted state;
            # this independently checks invariance under weight changes.
            candidates = independent_subsets(size)
            transversals = tuple(candidate for candidate in candidates
                                 if independent_hits(candidate, edges))
            cores = independent_core_basis(essential, candidates, transversals)
            counts["core_basis_total"] += len(cores)
            counts["maximum_core_basis_size"] = max(
                counts["maximum_core_basis_size"], len(cores))
            counts["sperner_bound_check_count"] += 1
            for weights in vectors:
                state = independent_state(size, edges, weights)
                require(state["cores"] == cores, "weight-independent core basis")
                counts["weighted_instance_count"] += 1
                counts["finite_core_value_check_count"] += 1
                counts["optimal_zero_closure_check_count"] += 1
                counts["optimal_core_total"] += len(state["optimal_cores"])
                counts["maximum_optimal_core_count"] = max(
                    counts["maximum_optimal_core_count"], len(state["optimal_cores"]))
                counts["optimal_minimizer_total"] += len(state["minimizers"])
                for direction in vectors:
                    counts["direction_pair_count"] += 1
                    full_costs = [independent_cost(selected, direction)
                                  for selected in state["minimizers"]]
                    core_costs = [independent_cost(core, direction)
                                  for core in state["optimal_cores"]]
                    require(min(full_costs) == min(core_costs),
                            "right finite-core minimum")
                    counts["right_core_minimum_check_count"] += 1
                    maximal = [tuple(sorted(frozenset(core).union(state["zero"])))
                               for core in state["optimal_cores"]]
                    require(max(full_costs) == max(independent_cost(core, direction)
                                                   for core in maximal),
                            "zero-expansion maximum")
                    counts["zero_expansion_maximum_check_count"] += 1
                    perturbed = tuple(Fraction(base, 1) + Fraction(step, 7)
                                      for base, step in zip(weights, direction))
                    direct_value = min(independent_cost(selected, perturbed)
                                       for selected in state["transversals"])
                    core_value = min(independent_cost(core, perturbed)
                                     for core in state["cores"])
                    require(direct_value == core_value, "perturbed affine value")
                    counts["perturbed_affine_value_check_count"] += 1
                    if all(step <= base for base, step in zip(weights, direction)):
                        counts["bilateral_direction_count"] += 1
                        require(all(direction[vertex] == 0
                                    for vertex in state["zero"]),
                                "bilateral zero-coordinate condition")
                        require(max(full_costs) == max(core_costs),
                                "left finite-core maximum")
                        counts["bilateral_core_maximum_check_count"] += 1
                        smooth = min(core_costs) == max(core_costs)
                        require(smooth == (len(frozenset(full_costs)) == 1),
                                "core constancy criterion")
                        counts["bilateral_smooth_direction_count" if smooth
                               else "bilateral_kink_direction_count"] += 1
    require(counts["hypergraph_count"] == 138
            and counts["weighted_instance_count"] == 3534
            and counts["direction_pair_count"] == 93978
            and counts["bilateral_direction_count"] == 27948, counts)
    require(counts["bilateral_smooth_direction_count"]
            + counts["bilateral_kink_direction_count"]
            == counts["bilateral_direction_count"], "bilateral partition")
    counts.update({
        "universe_sizes": [1, 2, 3],
        "weights_and_directions_audited": [0, 1, 2],
        "positive_secant": "1/7",
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def independent_phase_value(q, index, time):
    q, time = Fraction(q), Fraction(time)
    require(q > 1 and type(index) is int and index >= 1, (q, index))
    require(q ** (-index) <= time <= q ** (1 - index), "phase interval")
    # Independent closed form rather than the main end's finite slope sum.
    slope = q * (1 - q ** (-index)) / (q - 1)
    return (q / (q - 1)
            + q ** 2 / (q ** 2 - 1) * q ** (-2 * index)
            + slope * time)


def independent_kink_certificate(q, index):
    q = Fraction(q)
    require(q > 1 and type(index) is int and index >= 1, (q, index))
    base = q / (q - 1)
    second_sum = q ** 2 / (q ** 2 - 1)
    slope = q * (1 - q ** (-index)) / (q - 1)
    next_slope = q * (1 - q ** (-index - 1)) / (q - 1)
    lower = q ** (-index)
    upper = q ** (1 - index)
    midpoint = lower + (upper - lower) / 2
    value = independent_phase_value(q, index, midpoint)
    # Direct branch split with geometric tails written as ratios.
    split_value = ((1 + midpoint) * slope
                   + base * q ** (-index)
                   + second_sum * q ** (-2 * index))
    require(value == split_value, "independent phase split")
    require(independent_phase_value(q, index, lower)
            == independent_phase_value(q, index + 1, lower),
            "independent breakpoint continuity")
    require(next_slope - slope == q ** (-index) > 0,
            "independent strict slope change")
    secant = (independent_phase_value(q, index, lower) - base) / lower
    require(secant == slope + second_sum * q ** (-index),
            "independent base secant")
    return {
        "q": str(q), "phase_index": index,
        "breakpoint": str(lower),
        "interval_lower": str(lower), "interval_upper": str(upper),
        "audited_time": str(midpoint), "audited_value": str(value),
        "right_phase_slope": str(slope), "left_phase_slope": str(next_slope),
        "strict_slope_jump": str(next_slope - slope),
        "base_value": str(base), "base_right_derivative": str(base),
        "base_secant_at_breakpoint": str(secant),
        "direction_ell_one_norm": str(base),
        "base_weights_ell_one_norm": str(2 * base + second_sum),
        "value_for_all_time_at_least_one": str(base + second_sum),
        "essential_basis_finite": False,
        "all_actual_edges_have_size_two": True,
        "all_weights_and_direction_nonnegative_ell_one": True,
        "breakpoints_accumulate_at_zero": True,
        "finite_affine_representation_near_zero": False,
        "finite_right_derivative_despite_accumulation": True,
        "infinite_sets_enumerated": False,
    }


def independent_symbolic_audit():
    parameters = (
        (Fraction(2), 1), (Fraction(2), 4), (Fraction(3, 2), 2),
        (Fraction(5), 3), (Fraction(4, 3), 5),
    )
    rows = [independent_kink_certificate(*values) for values in parameters]
    require(all(Fraction(row["strict_slope_jump"]) > 0
                and Fraction(row["interval_lower"])
                < Fraction(row["interval_upper"]) for row in rows),
            "nondegenerate genuine phases")
    require(all(Fraction(row["base_right_derivative"])
                == Fraction(row["q"]) / (Fraction(row["q"]) - 1)
                for row in rows), "finite base right derivative")
    return {
        "arbitrary_real_parameter": "q>1",
        "arbitrary_positive_integer_phase": True,
        "phase_certificate_count": len(rows),
        "maximum_audited_phase_index": max(row["phase_index"] for row in rows),
        "breakpoint_formula": "t_n=q^(-n), n>=0",
        "phase_value_formula": "A+B*q^(-2N)+s_N*t on [q^(-N),q^(1-N)]",
        "right_derivative_formula": "A=q/(q-1)",
        "infinite_affine_pieces_accumulating_at_zero": True,
        "finite_edge_and_ell_one_hypotheses_hold": True,
        "finite_essential_basis_hypothesis_fails": True,
        "violation_count": 0,
    }


def build_audit():
    finite = independent_finite_audit()
    symbolic = independent_symbolic_audit()
    return {
        "finite_core_piecewise_theorem": {
            "arbitrary_nonempty_ground_set": True,
            "all_actual_edges_nonempty_and_finite": True,
            "finite_global_essential_basis": True,
            "finite_minimal_transversal_basis_supported_on_finite_union": True,
            "sperner_bound_for_core_basis": True,
            "optimal_value_is_finite_minimum_of_core_linear_forms": True,
            "all_optimal_solutions_are_zero_weight_expansions_of_finite_optimal_cores": True,
            "right_derivative_rule": "minimum direction cost on finite optimal cores",
            "left_derivative_rule": "maximum direction cost on finite optimal cores under bilateral admissibility",
            "two_sided_derivative_iff_direction_constant_on_finite_optimal_cores": True,
            "arbitrary_nonnegative_real_weights_and_ell_one_directions": True,
            "uniform_algorithm_for_arbitrary_infinite_inputs_claimed": False,
        },
        "infinite_accumulating_kink_boundary": {
            "all_actual_edges_have_size_two": True,
            "base_weights_and_direction_are_ell_one": True,
            "essential_basis_is_infinite": True,
            "infinitely_many_genuine_breakpoints_accumulate_at_zero": True,
            "base_right_derivative_is_finite": True,
            "finite_piecewise_linear_representation_survives_without_finite_essential_basis": False,
        },
        "finite_core_piecewise_audit": finite,
        "symbolic_accumulating_kink_audit": symbolic,
        "scope": {
            "finite_essential_basis_claimed_necessary_for_every_individual_model": False,
            "complete_optimal_set_horizon_stability_classification": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + symbolic["violation_count"],
    }


def witness_payload(result):
    return {
        "schema": "typeb.branch01.finite-core-piecewise-value.witness.v1",
        "round": 54, "claim_ids": ["B01-T149", "B01-T150"],
        "claims": [
            "On an arbitrary nonempty ground set, let every actual edge be nonempty and finite and suppose the global essential basis is finite. Its finite union supports the full inclusion-minimal transversal basis, which is finite and Sperner-bounded. For arbitrary nonnegative real weights, the optimum is the minimum of the finite core linear forms, every optimal solution is a zero-weight expansion of one of the finitely many optimal cores, and conversely. For every nonnegative ell-one direction, the right derivative is the minimum direction cost on these optimal cores; under bilateral admissibility the left derivative is their maximum, so two-sided differentiability is equivalent to constancy on the finite optimal cores. No uniform algorithm for arbitrary infinite inputs is claimed.",
            "For arbitrary real q>1, use disjoint pair edges {a_n,b_n}, base costs q^(-n) and q^(-n)+q^(-2n), and direction costs q^(-n),0. All edges have size two and both base weights and direction are ell-one. The value along the ray has genuine breakpoints t_n=q^(-n) accumulating at zero; on [q^(-N),q^(1-N)] it is A+B*q^(-2N)+s_N*t with A=q/(q-1), B=q^2/(q^2-1), and s_N=sum_{n<N}q^(-n). Adjacent slopes differ by q^(-N)>0. The base right derivative is nevertheless the finite value A. Thus finite edges, ell-one data, and a finite derivative do not give a finite-piece affine representation without a finite essential basis.",
        ],
        "main_module": "src/typeb/transport/branch01_finite_core_piecewise_value.py",
        "independent_verifier": "测试/只读分支01第054轮有限核心分段值验证.py",
        "theorem": "文档/分支01/定理/有限本质基的有限核心与最优值分段线性.md",
        "previous_round_witness": "见证/运输/branch01-essential-gap-semicontinuity.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only the proof-derived recursive core construction on explicit finite essential bases and arbitrary-q,N phase certificates are used. Finite hypergraphs, subsets, weights, directions and the fixed secant are separately named audits. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and arbitrary real q remain covered by the general proofs.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.finite-core-piecewise-value.witness.v1", "schema")
    require(payload["round"] == 54
            and payload["claim_ids"] == ["B01-T149", "B01-T150"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 54, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "direction_pair_count": payload["result"]["finite_core_piecewise_audit"][
            "direction_pair_count"],
        "phase_certificate_count": payload["result"][
            "symbolic_accumulating_kink_audit"]["phase_certificate_count"],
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
