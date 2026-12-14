"""Branch 01 round 054: finite cores and piecewise-linear transversal values.

The arbitrary-ground-set proof and the infinite accumulating-kink proof are in
this round's theorem document.  The recursive core construction is used only on
explicit finite essential bases.  Finite hypergraphs, weights, directions and
perturbations are separately named audits.  No saved target, solver, witness
fitting, or coefficient search is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from math import comb
from pathlib import Path

from . import branch01_compact_optimal_transversal as compact

require = compact.require
VerificationError = compact.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-finite-core-piecewise-value.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "8445a5c189685232ea760682aeda36d281f7ba09e3a1743a483dfe1cc13b9c4a"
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


def direct_cost(selected: Subset, weights) -> object:
    return sum((weights[vertex] for vertex in selected), Fraction(0))


def inclusion_minimal(family) -> tuple[Subset, ...]:
    """Normalize an explicit finite family and retain inclusion-minimal sets."""
    unique = sorted({tuple(sorted(set(edge))) for edge in family},
                    key=lambda edge: (len(edge), edge))
    require(all(edge for edge in unique), "empty actual edge")
    return tuple(edge for edge in unique
                 if not any(set(other) < set(edge) for other in unique))


def construct_minimal_transversal_cores(essential) -> tuple[Subset, ...]:
    """Proof-derived recursion on an explicit finite nonempty-edge basis.

    If C is the minimal-transversal basis for processed edges, adjoining one
    new edge E and minimizing C times join E gives exactly the new basis.
    """
    essential = inclusion_minimal(essential)
    cores = ((),)
    for edge in essential:
        expanded = {
            tuple(sorted(set(core).union((vertex,))))
            for core in cores for vertex in edge
        }
        cores = inclusion_minimal(expanded)
    return cores


def independent_direct_minimal_transversals(candidates, transversals):
    """Finite-target removal audit, not the recursive proof construction."""
    transversal_set = set(transversals)
    return tuple(sorted(
        (candidate for candidate in transversals
         if not any(other in transversal_set and set(other) < set(candidate)
                    for other in candidates)),
        key=lambda edge: (len(edge), edge)))


def finite_core_structure(universe_size: int, edges, weights) -> dict:
    """Audit one explicit finite hypergraph and one finite weight vector."""
    require(type(universe_size) is int and universe_size >= 1, universe_size)
    require(len(weights) == universe_size
            and all(weight >= 0 for weight in weights), weights)
    candidates = compact.bitmask_subsets(universe_size)
    transversals = tuple(candidate for candidate in candidates
                         if compact.hits_all(candidate, edges))
    essential = inclusion_minimal(edges)
    support = tuple(sorted({vertex for edge in essential for vertex in edge}))
    cores = construct_minimal_transversal_cores(essential)
    direct_cores = independent_direct_minimal_transversals(candidates, transversals)
    require(cores == direct_cores, (edges, cores, direct_cores))
    require(all(set(core) <= set(support) for core in cores), "core support")
    require(len(cores) <= comb(len(support), len(support) // 2),
            (essential, cores, "Sperner bound"))
    costs = {candidate: direct_cost(candidate, weights) for candidate in candidates}
    optimum = min(costs[candidate] for candidate in transversals)
    core_optimum = min(costs[core] for core in cores)
    require(optimum == core_optimum, (edges, weights, optimum, core_optimum))
    optimal_cores = tuple(core for core in cores if costs[core] == optimum)
    minimizers = tuple(candidate for candidate in transversals
                       if costs[candidate] == optimum)
    zero = tuple(vertex for vertex in range(universe_size) if weights[vertex] == 0)
    closure = {
        tuple(sorted(set(core).union(
            zero[index] for index in range(len(zero)) if mask & (1 << index))))
        for core in optimal_cores for mask in range(1 << len(zero))
    }
    require(set(minimizers) == closure, (edges, weights, minimizers, closure))
    for selected in minimizers:
        witnesses = [core for core in optimal_cores if set(core) <= set(selected)]
        require(witnesses, (selected, "no optimal core"))
        require(all(weights[vertex] == 0
                    for vertex in set(selected) - set(witnesses[0])),
                (selected, witnesses[0], "positive excess"))
    return {
        "candidates": candidates, "transversals": transversals,
        "essential": essential, "support": support, "cores": cores,
        "costs": costs, "optimum": optimum, "optimal_cores": optimal_cores,
        "minimizers": minimizers, "zero": zero, "closure": closure,
    }


def finite_core_piecewise_audit() -> dict:
    """Exhaustive finite targets; no finite result is used as the general proof."""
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
        vectors = tuple(itertools.product(range(3), repeat=size))
        for edges in compact.bitmask_hypergraphs(size):
            essential = inclusion_minimal(edges)
            cores = construct_minimal_transversal_cores(essential)
            counts["hypergraph_count"] += 1
            counts["empty_essential_basis_hypergraph_count"] += not essential
            counts["redundant_edge_hypergraph_count"] += len(essential) < len(edges)
            counts["core_basis_total"] += len(cores)
            counts["maximum_core_basis_size"] = max(
                counts["maximum_core_basis_size"], len(cores))
            counts["sperner_bound_check_count"] += 1
            for weights in vectors:
                state = finite_core_structure(size, edges, weights)
                counts["weighted_instance_count"] += 1
                counts["finite_core_value_check_count"] += 1
                counts["optimal_zero_closure_check_count"] += 1
                counts["optimal_core_total"] += len(state["optimal_cores"])
                counts["maximum_optimal_core_count"] = max(
                    counts["maximum_optimal_core_count"], len(state["optimal_cores"]))
                counts["optimal_minimizer_total"] += len(state["minimizers"])
                for direction in vectors:
                    counts["direction_pair_count"] += 1
                    full_costs = [direct_cost(selected, direction)
                                  for selected in state["minimizers"]]
                    core_costs = [direct_cost(core, direction)
                                  for core in state["optimal_cores"]]
                    require(min(full_costs) == min(core_costs),
                            (edges, weights, direction, "right core minimum"))
                    counts["right_core_minimum_check_count"] += 1
                    maximal = [tuple(sorted(set(core).union(state["zero"])))
                               for core in state["optimal_cores"]]
                    require(max(full_costs) == max(direct_cost(core, direction)
                                                   for core in maximal),
                            (edges, weights, direction, "zero-expansion maximum"))
                    counts["zero_expansion_maximum_check_count"] += 1

                    # One fixed positive secant is an audit of the affine-core
                    # formula, not a search for a derivative or a target value.
                    perturbed = tuple(Fraction(base) + Fraction(step, 7)
                                      for base, step in zip(weights, direction))
                    direct_value = min(direct_cost(selected, perturbed)
                                       for selected in state["transversals"])
                    affine_value = min(direct_cost(core, perturbed)
                                       for core in state["cores"])
                    require(direct_value == affine_value,
                            (edges, weights, direction, "perturbed affine value"))
                    counts["perturbed_affine_value_check_count"] += 1

                    if all(step <= base for base, step in zip(weights, direction)):
                        counts["bilateral_direction_count"] += 1
                        require(all(direction[vertex] == 0
                                    for vertex in state["zero"]),
                                "bilateral direction on zero-weight coordinates")
                        require(max(full_costs) == max(core_costs),
                                (edges, weights, direction, "left core maximum"))
                        counts["bilateral_core_maximum_check_count"] += 1
                        smooth = min(core_costs) == max(core_costs)
                        require(smooth == (min(full_costs) == max(full_costs)),
                                "finite-core differentiability criterion")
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


def phase_affine_value(q: Fraction, index: int, time: Fraction) -> Fraction:
    """Proof-derived affine phase on [q^(-N),q^(1-N)], N>=1."""
    q, time = Fraction(q), Fraction(time)
    require(q > 1 and type(index) is int and index >= 1, (q, index))
    require(q ** (-index) <= time <= q ** (1 - index),
            (q, index, time, "phase interval"))
    base = q / (q - 1)
    second_sum = q ** 2 / (q ** 2 - 1)
    slope = sum((q ** (-n) for n in range(index)), Fraction(0))
    return base + second_sum * q ** (-2 * index) + slope * time


def accumulating_kink_certificate(q: Fraction, index: int) -> dict:
    """Arbitrary q>1 and N>=1: a genuine kink at q^(-N)."""
    q = Fraction(q)
    require(q > 1 and type(index) is int and index >= 1, (q, index))
    base = q / (q - 1)
    second_sum = q ** 2 / (q ** 2 - 1)
    slope = sum((q ** (-n) for n in range(index)), Fraction(0))
    next_slope = slope + q ** (-index)
    lower = q ** (-index)
    upper = q ** (1 - index)
    midpoint = (lower + upper) / 2
    value = phase_affine_value(q, index, midpoint)
    # Independent split within the proof-derived formula: indices below N are
    # still linear; indices at least N have switched to their constant branch.
    split_value = (
        sum((q ** (-n) + midpoint * q ** (-n) for n in range(index)), Fraction(0))
        + base * q ** (-index) + second_sum * q ** (-2 * index)
    )
    require(value == split_value, (q, index, "phase split"))
    require(phase_affine_value(q, index, lower)
            == phase_affine_value(q, index + 1, lower),
            (q, index, "breakpoint continuity"))
    require(next_slope - slope == q ** (-index) > 0,
            (q, index, "strict slope change"))
    secant = ((phase_affine_value(q, index, lower) - base) / lower)
    require(secant == slope + second_sum * q ** (-index),
            (q, index, "base secant"))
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


def symbolic_accumulating_kink_audit() -> dict:
    """Replay exact proof-derived phases; no infinite set is enumerated."""
    parameters = (
        (Fraction(2), 1), (Fraction(2), 4), (Fraction(3, 2), 2),
        (Fraction(5), 3), (Fraction(4, 3), 5),
    )
    rows = [accumulating_kink_certificate(*values) for values in parameters]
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


def build_audit() -> dict:
    finite = finite_core_piecewise_audit()
    symbolic = symbolic_accumulating_kink_audit()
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


def witness_payload(result: dict) -> dict:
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


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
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
