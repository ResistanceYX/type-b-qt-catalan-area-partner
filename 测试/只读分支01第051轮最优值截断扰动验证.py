"""Independent standard-library verification for branch 01 round 051.

Independent bit-product power sets, independent set-based hitting tests and
independent direct prefix minima are used.  Normal build_audit reads no
repository file and performs no infinite enumeration.  Only --verify reads
an explicitly selected witness.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-value-horizon-perturbation.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "485ae972b0d9172b3b8f5c186761da4176fd73ffa90923802fbdd67cd277d153"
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


def independent_bound(gap, norm):
    require(gap > 0 and norm >= 0, (gap, norm))
    return None if norm == 0 else gap / (2 * norm)


def independent_subsets(universe):
    """Independent bit-product enumeration, not the main mask/cardinality path."""
    return tuple(tuple(vertex for vertex, bit in zip(universe, bits) if bit)
                 for bits in itertools.product((0, 1), repeat=len(universe)))


def independent_layers(universe):
    edges = independent_subsets(universe)[1:]
    layers = []
    for bits in itertools.product((0, 1), repeat=len(edges)):
        layers.append(tuple(edge for edge, bit in zip(edges, bits) if bit))
    return tuple(layers)


def independent_hits(selected, edges):
    chosen = frozenset(selected)
    return all(chosen.isdisjoint(edge) is False for edge in edges)


def independent_timed_data(universe, timed_layers):
    normalized = []
    seen = set()
    for order, layer in timed_layers:
        for edge in layer:
            require(edge and set(edge) <= set(universe), (universe, edge))
            normalized.append((order, edge))
            seen.add(edge)
    first = {edge: min(order for order, current in normalized if current == edge)
             for edge in seen}
    return first


def independent_cost(selected, weights):
    return sum((weights[vertex] for vertex in selected), Fraction(0))


def independent_state(candidates, first, global_families, weights):
    costs = {candidate: independent_cost(candidate, weights) for candidate in candidates}
    globals_set = frozenset(global_families)
    optimum = min(costs[candidate] for candidate in global_families)
    blocking = {}
    for candidate in candidates:
        if candidate not in globals_set:
            missed = [order for edge, order in first.items()
                      if independent_hits(candidate, (edge,)) is False]
            require(missed, (candidate, "global candidate"))
            blocking[candidate] = min(missed)
    cheap = tuple(candidate for candidate in blocking
                  if costs[candidate] < optimum)
    beta = max((blocking[candidate] for candidate in cheap), default=0)
    early_values = {}
    for horizon_value in (1, 2, 3):
        early_edges = tuple(edge for edge, order in first.items()
                            if order < horizon_value)
        early = tuple(candidate for candidate in candidates
                      if independent_hits(candidate, early_edges))
        early_values[horizon_value] = min(costs[candidate] for candidate in early)
        require((early_values[horizon_value] == optimum) == (horizon_value > beta),
                (weights, horizon_value, beta))
    return {"costs": costs, "optimum": optimum, "blocking": blocking,
            "cheap": cheap, "beta": beta, "early_values": early_values}


def independent_shift(weights, direction, denominator):
    require(type(denominator) is int and denominator >= 1, denominator)
    return {vertex: weights[vertex] + Fraction(direction[vertex], denominator)
            for vertex in weights}


def independent_finite_audit():
    counts = {
        "presentation_count": 0,
        "base_direction_pair_count": 0,
        "base_horizon_distribution": {"1": 0, "2": 0, "3": 0},
        "late_witness_direction_pair_count": 0,
        "late_witness_check_count": 0,
        "late_witness_prefix_value_check_count": 0,
        "late_witness_denominator_max": 1,
        "strict_gap_pair_count": 0,
        "zero_gap_pair_count": 0,
        "full_prefix_pair_count": 0,
        "strict_gap_local_constancy_check_count": 0,
        "full_prefix_constancy_check_count": 0,
        "value_lipschitz_check_count": 0,
        "direct_state_build_count": 0,
        "violation_count": 0,
    }
    for size in (1, 2):
        universe = tuple(range(1, size + 1))
        candidates = independent_subsets(universe)
        layers = independent_layers(universe)
        vectors = tuple(itertools.product((0, 1, 2), repeat=size))
        for layer_zero in layers:
            for layer_one in layers:
                for layer_two in layers:
                    first = independent_timed_data(
                        universe, ((0, layer_zero), (1, layer_one), (2, layer_two)))
                    global_families = tuple(
                        candidate for candidate in candidates
                        if independent_hits(candidate, tuple(first)))
                    counts["presentation_count"] += 1
                    for base_vector in vectors:
                        base_weights = {vertex: Fraction(value)
                                        for vertex, value in zip(universe, base_vector)}
                        base = independent_state(
                            candidates, first, global_families, base_weights)
                        counts["direct_state_build_count"] += 1
                        counts["base_horizon_distribution"][str(base["beta"] + 1)] += len(vectors)
                        for direction_vector in vectors:
                            counts["base_direction_pair_count"] += 1
                            direction = dict(zip(universe, direction_vector))
                            norm = sum(direction_vector)
                            pair_has_witness = False
                            checked_denominators = set()
                            for horizon_value in (1, 2, 3):
                                witnesses = tuple(
                                    candidate for candidate in base["cheap"]
                                    if base["blocking"][candidate] >= horizon_value)
                                pair_has_witness |= bool(witnesses)
                                for witness in witnesses:
                                    gap = base["optimum"] - base["costs"][witness]
                                    require(gap > 0, "strict base witness")
                                    denominator = 2 * norm + 1 if norm else 1
                                    require(Fraction(norm, denominator) < gap / 2,
                                            "independent delta/2")
                                    key = (denominator, horizon_value)
                                    if key in checked_denominators:
                                        continue
                                    checked_denominators.add(key)
                                    perturbed_weights = independent_shift(
                                        base_weights, direction, denominator)
                                    perturbed = independent_state(
                                        candidates, first, global_families, perturbed_weights)
                                    counts["direct_state_build_count"] += 1
                                    distance = Fraction(norm, denominator)
                                    require(abs(perturbed["optimum"] - base["optimum"])
                                            <= distance, "independent Lipschitz")
                                    counts["value_lipschitz_check_count"] += 1
                                    for current in witnesses:
                                        require(perturbed["costs"][current]
                                                < perturbed["optimum"], "independent witness")
                                        require(perturbed["beta"]
                                                >= perturbed["blocking"][current]
                                                >= horizon_value, "independent lsc")
                                        counts["late_witness_check_count"] += 1
                                    require(perturbed["early_values"][horizon_value]
                                            < perturbed["optimum"], "independent cheap prefix")
                                    counts["late_witness_prefix_value_check_count"] += 1
                                    counts["late_witness_denominator_max"] = max(
                                        counts["late_witness_denominator_max"], denominator)
                            counts["late_witness_direction_pair_count"] += pair_has_witness

                            first_stable = base["beta"] + 1
                            if first_stable <= 3:
                                late_non_global = tuple(
                                    candidate for candidate, order in base["blocking"].items()
                                    if order >= first_stable)
                                gaps = tuple(base["costs"][candidate] - base["optimum"]
                                             for candidate in late_non_global)
                                require(all(gap >= 0 for gap in gaps), "independent stable gap")
                                lower_witnesses = tuple(
                                    candidate for candidate in base["cheap"]
                                    if base["blocking"][candidate] >= base["beta"])
                                lower_gap = (max(base["optimum"] - base["costs"][candidate]
                                                 for candidate in lower_witnesses)
                                             if base["beta"] > 0 else None)
                                require(base["beta"] == 0 or lower_gap > 0,
                                        "independent lower witness")
                                if not late_non_global:
                                    counts["full_prefix_pair_count"] += 1
                                    kind = "full"
                                    required_gap = lower_gap
                                else:
                                    gap = min(gaps)
                                    if gap == 0:
                                        counts["zero_gap_pair_count"] += 1
                                        continue
                                    counts["strict_gap_pair_count"] += 1
                                    kind = "gap"
                                    required_gap = (gap if lower_gap is None
                                                    else min(gap, lower_gap))
                                denominator = (int(2 * norm / required_gap) + 1
                                               if norm and required_gap is not None else 1)
                                if required_gap is not None:
                                    require(Fraction(norm, denominator) < required_gap / 2,
                                            "independent combined radius")
                                perturbed_weights = independent_shift(
                                    base_weights, direction, denominator)
                                perturbed = independent_state(
                                    candidates, first, global_families, perturbed_weights)
                                counts["direct_state_build_count"] += 1
                                require(perturbed["early_values"][first_stable]
                                        == perturbed["optimum"], "independent preserved prefix")
                                require(perturbed["beta"] == base["beta"],
                                        "independent local constancy")
                                counts["strict_gap_local_constancy_check_count"
                                       if kind == "gap"
                                       else "full_prefix_constancy_check_count"] += 1
    require(counts["presentation_count"] == 520
            and counts["base_direction_pair_count"] == 41544
            and counts["strict_gap_pair_count"] + counts["zero_gap_pair_count"]
            + counts["full_prefix_pair_count"] == counts["base_direction_pair_count"],
            counts)
    counts["finite_enumeration_replaces_general_proof"] = False
    return counts


def independent_base_prefix(horizon_value, last, base):
    require(type(horizon_value) is int and horizon_value >= 1, horizon_value)
    return Fraction(0) if horizon_value <= last else base


def independent_finite_certificate(last, target, base, increment):
    require(type(last) is int and type(target) is int and 0 <= last < target,
            (last, target))
    require(base > 0 and increment > 0, (base, increment))
    rows = []
    audited = sorted(value for value in {1, last, last + 1, target, target + 1}
                     if value >= 1)
    for horizon_value in audited:
        base_early = independent_base_prefix(horizon_value, last, base)
        # Independent three-way branch, not a call to the main formula.
        if horizon_value < last + 1:
            perturbed_early = Fraction(0)
        elif horizon_value < target + 1:
            perturbed_early = base
        else:
            perturbed_early = base + increment
        base_exact = base_early == base
        perturbed_exact = perturbed_early == base + increment
        require(base_exact == (horizon_value > last), "independent base chain")
        require(perturbed_exact == (horizon_value > target), "independent target chain")
        rows.append({"horizon": horizon_value,
                     "base_early_value": str(base_early),
                     "perturbed_early_value": str(perturbed_early),
                     "base_exact": base_exact, "perturbed_exact": perturbed_exact})
    return {
        "base_last_positive_coordinate": last,
        "perturbation_positive_coordinate": target,
        "base_value": str(base), "perturbed_value": str(base + increment),
        "ell_one_distance": str(increment),
        "base_beta": last, "perturbed_beta": target,
        "base_value_horizon": last + 1, "perturbed_value_horizon": target + 1,
        "base_global_minimizer": "all nonnegative integers",
        "perturbed_global_minimizer": "all nonnegative integers",
        "rows": rows,
    }


def independent_infinite_certificate(last, base, increment, horizons):
    require(type(last) is int and last >= 0, last)
    require(base > 0 and increment > 0, (base, increment))
    require(horizons and all(type(value) is int and value >= 1 for value in horizons),
            horizons)
    require(tuple(sorted(set(horizons))) == horizons, horizons)
    rows = []
    for horizon_value in horizons:
        base_early = independent_base_prefix(horizon_value, last, base)
        if horizon_value <= last:
            perturbed_early = Fraction(0)
            tail_gap = base + increment
        else:
            # Independently sum the finite geometric prefix, then subtract it
            # from the total; no infinite set or series object is enumerated.
            term_count = horizon_value - last - 1
            prefix_sum = sum((increment / Fraction(2 ** j)
                              for j in range(1, term_count + 1)), Fraction(0))
            tail_gap = increment - prefix_sum
            perturbed_early = base + prefix_sum
        require(tail_gap > 0 and perturbed_early < base + increment,
                "independent positive tail")
        require((base_early == base) == (horizon_value > last),
                "independent infinite base")
        rows.append({"horizon": horizon_value,
                     "initial_segment_blocking_time": horizon_value,
                     "base_early_value": str(base_early),
                     "perturbed_early_value": str(perturbed_early),
                     "strict_tail_gap": str(tail_gap),
                     "base_exact": base_early == base, "perturbed_exact": False})
    return {
        "base_last_positive_coordinate": last,
        "tail_law": "v_(B+j)=increment/2^j for every integer j>=1",
        "base_value": str(base), "perturbed_value": str(base + increment),
        "ell_one_distance": str(increment),
        "base_beta": last, "perturbed_beta": "infinity",
        "base_value_horizon": last + 1, "perturbed_value_horizon": "infinity",
        "all_finite_prefixes_strictly_cheap": True,
        "infinite_set_enumerated": False, "rows": rows,
    }


def independent_symbolic_audit():
    finite_parameters = (
        (0, 1, Fraction(1), Fraction(1)),
        (0, 4, Fraction(2), Fraction(1, 3)),
        (2, 5, Fraction(3, 2), Fraction(2)),
        (4, 9, Fraction(5), Fraction(1, 7)),
    )
    finite_rows = [independent_finite_certificate(*parameters)
                   for parameters in finite_parameters]
    infinite_rows = []
    infinite_row_count = 0
    for last, base, increment in (
            (0, Fraction(1), Fraction(1)),
            (2, Fraction(3, 2), Fraction(1, 4)),
            (4, Fraction(2), Fraction(3))):
        audited = tuple(sorted({1, last + 1, last + 2, last + 5}))
        row = independent_infinite_certificate(last, base, increment, audited)
        infinite_rows.append(row)
        infinite_row_count += len(row["rows"])
    require(all(row["perturbed_beta"] > row["base_beta"] for row in finite_rows),
            "independent finite jumps")
    require(all(row["perturbed_beta"] == "infinity" for row in infinite_rows),
            "independent infinite jumps")
    return {
        "finite_jump_certificate_count": len(finite_rows),
        "finite_jump_prefix_row_count": sum(len(row["rows"]) for row in finite_rows),
        "infinite_jump_certificate_count": len(infinite_rows),
        "infinite_jump_prefix_row_count": infinite_row_count,
        "maximum_audited_finite_beta_jump": max(
            row["perturbed_beta"] - row["base_beta"] for row in finite_rows),
        "arbitrary_base_and_target_parameters": True,
        "arbitrarily_small_positive_ell_one_distance": True,
        "optimal_value_remains_lipschitz": True,
        "violation_count": 0,
    }


def build_audit():
    finite = independent_finite_audit()
    jumps = independent_symbolic_audit()
    return {
        "one_sided_stability_theorem": {
            "arbitrary_nonempty_ground_set": True,
            "all_actual_edges_nonempty_and_finite": True,
            "arbitrary_nonnegative_real_weights_with_finite_optimum": True,
            "ell_one_perturbations": True,
            "late_witness_strict_distance_rule": "delta/2",
            "beta_and_value_horizon_lower_semicontinuous": True,
            "infinite_base_beta_forces_perturbed_beta_to_infinity": True,
            "positive_first_stable_prefix_gap_gives_local_constancy": True,
            "positive_gap_claimed_necessary": False,
            "optimal_value_continuity_implies_horizon_continuity": False,
        },
        "single_point_chain_boundary": {
            "arbitrary_base_beta_and_larger_finite_target": True,
            "finite_to_infinite_jump_with_summable_tail": True,
            "all_edges_are_singletons": True,
            "upper_semicontinuity_fails": True,
            "mechanism": "late strict-cost witnesses and vanishing positive tail gaps",
        },
        "finite_perturbation_audit": finite,
        "symbolic_jump_audit": jumps,
        "scope": {
            "optimal_set_horizon_stability_classified": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "nonaffine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + jumps["violation_count"],
    }


def witness_payload(result):
    return {
        "schema": "typeb.branch01.value-horizon-perturbation.witness.v1",
        "round": 51, "claim_ids": ["B01-T143", "B01-T144"],
        "claims": [
            "For an arbitrary nonempty ground set and fixed timed hypergraph with nonempty finite actual edges, let the base optimum be finite. If S is a strict-cost witness with blocking time at least T and gap delta, every perturbation of ell-one distance strictly below delta/2 keeps S strictly cheaper than the perturbed global optimum, so its beta remains at least T. Consequently beta and the value horizon are lower semicontinuous under ell-one convergence, and infinite base beta forces perturbed beta to diverge to infinity. A strictly positive minimum cost gap on non-global transversals at the first stable prefix gives local constancy; this positive-gap condition is sufficient, not asserted necessary.",
            "For arbitrary integer B>=0, arbitrary R>B, and arbitrary positive real a,epsilon, the singleton-edge chain with layer {m} at time m and base weight a only at coordinate B has beta=B and value a. Adding epsilon only at coordinate R changes beta to R and the value to a+epsilon. Adding epsilon/2^j at every coordinate B+j, j>=1, has ell-one distance epsilon and changes beta to infinity while the value remains a+epsilon. Thus arbitrarily small ell-one perturbations can cause arbitrary finite delays or finite-to-infinite jumps, ruling out upper semicontinuity even though the optimal value remains Lipschitz.",
        ],
        "main_module": "src/typeb/transport/branch01_value_horizon_perturbation.py",
        "independent_verifier": "测试/只读分支01第051轮最优值截断扰动验证.py",
        "theorem": "文档/分支01/定理/计时横超最优值截断的权重扰动.md",
        "previous_round_witness": "见证/运输/branch01-transversal-directional-derivative.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived neighborhood bounds and arbitrary-parameter singleton-chain certificates are constructed. Finite timed presentations, subsets, weights, directions, and prefix optimizations are separately named audits. No saved target, solver, witness fitting, or coefficient search is used; infinite tails are symbolic and are never enumerated.",
        "result": result,
    }


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.value-horizon-perturbation.witness.v1",
            "schema")
    require(payload["round"] == 51
            and payload["claim_ids"] == ["B01-T143", "B01-T144"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 51, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "late_witness_check_count": payload["result"]["finite_perturbation_audit"][
            "late_witness_check_count"],
        "infinite_jump_prefix_row_count": payload["result"]["symbolic_jump_audit"][
            "infinite_jump_prefix_row_count"],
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
