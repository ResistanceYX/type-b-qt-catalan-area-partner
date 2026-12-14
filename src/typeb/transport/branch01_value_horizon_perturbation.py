"""Branch 01 round 051: one-sided stability of value horizons.

General proofs are in the theorem document.  Symbolic late-witness and
single-point-chain certificates are constructed without target fitting.
All finite enumerations are audit-only.  No saved target, solver, witness
fitting, or coefficient search is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_finite_dual_certificate as dual
from . import branch01_layered_finite_edge_horizon as layered
from . import branch01_weighted_optimum_horizon as horizon

require = dual.require
VerificationError = dual.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-value-horizon-perturbation.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "485ae972b0d9172b3b8f5c186761da4176fd73ffa90923802fbdd67cd277d153"
)
Subset = tuple[int, ...]
Layer = tuple[Subset, ...]
TimedLayer = tuple[int, Layer]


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


def strict_neighborhood_bound(gap: Fraction, direction_norm: Fraction):
    """Return delta/(2*norm); strict distances below it preserve the proof."""
    require(gap > 0 and direction_norm >= 0, (gap, direction_norm))
    return None if direction_norm == 0 else gap / (2 * direction_norm)


def direct_cost(selected: Subset, weights: dict[int, Fraction]) -> Fraction:
    return sum((weights[vertex] for vertex in selected), Fraction(0))


def finite_state(candidates, first, global_families, weights):
    """Finite target audit: direct costs, beta, blocking times and prefixes."""
    costs = {candidate: direct_cost(candidate, weights) for candidate in candidates}
    global_set = set(global_families)
    optimum = min(costs[candidate] for candidate in global_families)
    blocking = {candidate: horizon.first_blocking_time(candidate, first)
                for candidate in candidates if candidate not in global_set}
    cheap = tuple(candidate for candidate, order in blocking.items()
                  if costs[candidate] < optimum)
    beta = max((blocking[candidate] for candidate in cheap), default=0)
    early_values = {}
    for horizon_value in (1, 2, 3):
        early = tuple(candidate for candidate in candidates
                      if candidate in global_set or blocking[candidate] >= horizon_value)
        early_values[horizon_value] = min(costs[candidate] for candidate in early)
        require((early_values[horizon_value] == optimum) == (horizon_value > beta),
                (weights, horizon_value, beta, early_values[horizon_value], optimum))
    return {"costs": costs, "optimum": optimum, "blocking": blocking,
            "cheap": cheap, "beta": beta, "early_values": early_values}


def shifted_weights(weights, direction, denominator: int):
    require(type(denominator) is int and denominator >= 1, denominator)
    return {vertex: Fraction(weights[vertex]) + Fraction(direction[vertex], denominator)
            for vertex in weights}


def finite_perturbation_audit() -> dict:
    """Audit every small timed presentation and every {0,1,2} base/direction pair."""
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
        candidates = tuple(sorted(dual.mask_subsets(universe),
                                  key=lambda edge: (len(edge), edge)))
        layers = layered.layer_families_audit(universe)
        vectors = tuple(itertools.product(range(3), repeat=size))
        for zeroth in layers:
            for first_layer in layers:
                for second in layers:
                    raw = ((0, zeroth), (1, first_layer), (2, second))
                    _, _, first, _, _ = horizon.timed_data(universe, raw)
                    global_families = tuple(
                        candidate for candidate in candidates
                        if dual.hits_every_edge(candidate, tuple(first)))
                    counts["presentation_count"] += 1
                    for base_vector in vectors:
                        base_weights = {vertex: Fraction(value)
                                        for vertex, value in zip(universe, base_vector)}
                        base = finite_state(candidates, first, global_families, base_weights)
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
                                if witnesses:
                                    pair_has_witness = True
                                for witness in witnesses:
                                    gap = base["optimum"] - base["costs"][witness]
                                    require(gap > 0, (base_vector, witness, gap))
                                    denominator = 2 * norm + 1 if norm else 1
                                    require(Fraction(norm, denominator) < gap / 2,
                                            (norm, denominator, gap))
                                    key = (denominator, horizon_value)
                                    if key in checked_denominators:
                                        continue
                                    checked_denominators.add(key)
                                    perturbed_weights = shifted_weights(
                                        base_weights, direction, denominator)
                                    perturbed = finite_state(
                                        candidates, first, global_families, perturbed_weights)
                                    counts["direct_state_build_count"] += 1
                                    distance = Fraction(norm, denominator)
                                    require(abs(perturbed["optimum"] - base["optimum"])
                                            <= distance, "value Lipschitz")
                                    counts["value_lipschitz_check_count"] += 1
                                    # Check every witness at this denominator, not only the first.
                                    for current in witnesses:
                                        require(perturbed["costs"][current]
                                                < perturbed["optimum"],
                                                (base_vector, direction_vector, current,
                                                 denominator, "late witness"))
                                        require(perturbed["beta"]
                                                >= perturbed["blocking"][current]
                                                >= horizon_value,
                                                (base_vector, direction_vector, current,
                                                 denominator, "lower semicontinuity"))
                                        counts["late_witness_check_count"] += 1
                                    require(perturbed["early_values"][horizon_value]
                                            < perturbed["optimum"],
                                            (base_vector, direction_vector, denominator,
                                             horizon_value, "prefix remains cheap"))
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
                                require(all(gap >= 0 for gap in gaps), "stable prefix gap")
                                lower_witnesses = tuple(
                                    candidate for candidate in base["cheap"]
                                    if base["blocking"][candidate] >= base["beta"])
                                lower_gap = (max(base["optimum"] - base["costs"][candidate]
                                                 for candidate in lower_witnesses)
                                             if base["beta"] > 0 else None)
                                require(base["beta"] == 0 or lower_gap > 0,
                                        "lower semicontinuity witness at beta")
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
                                            (norm, denominator, required_gap,
                                             "combined local constancy radius"))
                                perturbed_weights = shifted_weights(
                                    base_weights, direction, denominator)
                                perturbed = finite_state(
                                    candidates, first, global_families, perturbed_weights)
                                counts["direct_state_build_count"] += 1
                                require(perturbed["early_values"][first_stable]
                                        == perturbed["optimum"],
                                        (kind, "stable prefix preserved"))
                                require(perturbed["beta"] == base["beta"],
                                        (kind, "local horizon constancy"))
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


def chain_base_early_value(horizon_value: int, last: int, base: Fraction) -> Fraction:
    """Cost of I_T={0,...,T-1} when only coordinate B has base weight a."""
    require(type(horizon_value) is int and horizon_value >= 1, horizon_value)
    return base if horizon_value > last else Fraction(0)


def finite_delay_certificate(last: int, target: int, base: Fraction,
                             increment: Fraction) -> dict:
    """Arbitrary B<R singleton-edge chain with a one-coordinate perturbation."""
    require(type(last) is int and type(target) is int and 0 <= last < target,
            (last, target))
    require(base > 0 and increment > 0, (base, increment))
    global_base = base
    global_perturbed = base + increment
    rows = []
    audited_horizons = sorted(value for value in
                              {1, last, last + 1, target, target + 1} if value >= 1)
    for horizon_value in audited_horizons:
        require(horizon_value >= 1, horizon_value)
        base_early = chain_base_early_value(horizon_value, last, base)
        if horizon_value <= last:
            perturbed_early = Fraction(0)
        elif horizon_value <= target:
            perturbed_early = base
        else:
            perturbed_early = global_perturbed
        base_exact = base_early == global_base
        perturbed_exact = perturbed_early == global_perturbed
        require(base_exact == (horizon_value > last), "base chain horizon")
        require(perturbed_exact == (horizon_value > target), "perturbed chain horizon")
        rows.append({"horizon": horizon_value,
                     "base_early_value": str(base_early),
                     "perturbed_early_value": str(perturbed_early),
                     "base_exact": base_exact, "perturbed_exact": perturbed_exact})
    return {
        "base_last_positive_coordinate": last,
        "perturbation_positive_coordinate": target,
        "base_value": str(global_base),
        "perturbed_value": str(global_perturbed),
        "ell_one_distance": str(increment),
        "base_beta": last, "perturbed_beta": target,
        "base_value_horizon": last + 1,
        "perturbed_value_horizon": target + 1,
        "base_global_minimizer": "all nonnegative integers",
        "perturbed_global_minimizer": "all nonnegative integers",
        "rows": rows,
    }


def infinite_delay_certificate(last: int, base: Fraction, increment: Fraction,
                               horizons: tuple[int, ...]) -> dict:
    """Use v_(B+j)=increment/2**j for j>=1; the ell-one sum is increment."""
    require(type(last) is int and last >= 0, last)
    require(base > 0 and increment > 0, (base, increment))
    require(horizons and all(type(value) is int and value >= 1 for value in horizons),
            horizons)
    require(tuple(sorted(set(horizons))) == horizons, horizons)
    rows = []
    for horizon_value in horizons:
        base_early = chain_base_early_value(horizon_value, last, base)
        if horizon_value <= last:
            perturbed_early = Fraction(0)
            tail_gap = base + increment
        else:
            exponent = horizon_value - last - 1
            tail_gap = increment / Fraction(2 ** exponent)
            perturbed_early = base + increment - tail_gap
        require(base_early == base if horizon_value > last else base_early == 0,
                "base value")
        require(perturbed_early < base + increment and tail_gap > 0,
                (horizon_value, "infinite tail remains"))
        require((base_early == base) == (horizon_value > last), "base exactness")
        rows.append({"horizon": horizon_value, "initial_segment_blocking_time": horizon_value,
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
        "infinite_set_enumerated": False,
        "rows": rows,
    }


def symbolic_jump_audit() -> dict:
    finite_parameters = (
        (0, 1, Fraction(1), Fraction(1)),
        (0, 4, Fraction(2), Fraction(1, 3)),
        (2, 5, Fraction(3, 2), Fraction(2)),
        (4, 9, Fraction(5), Fraction(1, 7)),
    )
    finite_rows = [finite_delay_certificate(*parameters)
                   for parameters in finite_parameters]
    infinite_parameters = (
        (0, Fraction(1), Fraction(1)),
        (2, Fraction(3, 2), Fraction(1, 4)),
        (4, Fraction(2), Fraction(3)),
    )
    infinite_rows = []
    infinite_row_count = 0
    for last, base, increment in infinite_parameters:
        horizons = tuple(sorted({1, last + 1, last + 2, last + 5}))
        row = infinite_delay_certificate(last, base, increment, horizons)
        infinite_rows.append(row)
        infinite_row_count += len(row["rows"])
    require(all(row["perturbed_beta"] > row["base_beta"] for row in finite_rows),
            "strict finite jumps")
    require(all(row["perturbed_beta"] == "infinity" for row in infinite_rows),
            "finite-to-infinite jumps")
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


def build_audit() -> dict:
    finite = finite_perturbation_audit()
    jumps = symbolic_jump_audit()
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


def witness_payload(result: dict) -> dict:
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


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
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
