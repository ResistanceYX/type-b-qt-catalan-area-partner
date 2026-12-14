"""Branch 01 round 056: exact asymptotic transversal lines.

The arbitrary-ground-set proof, including the infinite-intercept case, is in
this round's theorem document.  Finite hypergraphs are separately named audits.
Infinite pair models use only proof-derived prefix bands and geometric tails.
No saved target, solver, witness fitting, or coefficient search is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_compact_optimal_transversal as compact

require = compact.require
VerificationError = compact.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-asymptotic-transversal-line.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "d6949e4cbfef8ac7189a5319a053303460e54b7dbbdab97bc2c504fdce4d3758"
)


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


def ray_value(transversals, base_weights, direction_weights, time: Fraction) -> Fraction:
    """Direct finite-target value; infinite extended sums are never enumerated."""
    time = Fraction(time)
    require(time >= 0 and transversals, time)
    return min(Fraction(compact.additive_cost(selected, base_weights))
               + time * compact.additive_cost(selected, direction_weights)
               for selected in transversals)


def active_cost_pairs(transversals, base_weights, direction_weights,
                      time: Fraction) -> tuple[tuple[Fraction, Fraction], ...]:
    value = ray_value(transversals, base_weights, direction_weights, time)
    pairs = set()
    for selected in transversals:
        base = Fraction(compact.additive_cost(selected, base_weights))
        direction = Fraction(compact.additive_cost(selected, direction_weights))
        if base + Fraction(time) * direction == value:
            pairs.add((base, direction))
    return tuple(sorted(pairs))


def finite_asymptotic_parameters(transversals, base_weights, direction_weights):
    direction_optimum = min(compact.additive_cost(selected, direction_weights)
                            for selected in transversals)
    optimal = [selected for selected in transversals
               if compact.additive_cost(selected, direction_weights)
               == direction_optimum]
    intercept = min(compact.additive_cost(selected, base_weights)
                    for selected in optimal)
    intercept_optimal = [selected for selected in optimal
                         if compact.additive_cost(selected, base_weights) == intercept]
    return Fraction(direction_optimum), Fraction(intercept), optimal, intercept_optimal


def finite_transversal_audit() -> dict:
    """Exhaustive finite targets only; the general proof uses compactness."""
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "empty_hypergraph_count": 0,
        "weighted_instance_count": 0,
        "transversal_total": 0,
        "direction_optimal_transversal_total": 0,
        "intercept_optimal_transversal_total": 0,
        "multiple_direction_optimum_instance_count": 0,
        "multiple_intercept_optimum_instance_count": 0,
        "positive_direction_optimum_instance_count": 0,
        "positive_intercept_instance_count": 0,
        "finite_value_check_count": 0,
        "defect_bound_check_count": 0,
        "defect_order_check_count": 0,
        "ratio_lower_bound_check_count": 0,
        "ratio_order_check_count": 0,
        "asymptotic_value_check_count": 0,
        "asymptotic_active_set_check_count": 0,
        "asymptotic_derivative_check_count": 0,
        "violation_count": 0,
    }
    for universe_size in (1, 2, 3):
        counts["universe_size_total"] += universe_size
        subsets = compact.bitmask_subsets(universe_size)
        for edges in compact.bitmask_hypergraphs(universe_size):
            counts["hypergraph_count"] += 1
            counts["empty_hypergraph_count"] += not edges
            transversals = tuple(selected for selected in subsets
                                 if compact.hits_all(selected, edges))
            require(transversals, "finite transversal family")
            counts["transversal_total"] += len(transversals) * (4 ** universe_size)
            for base_weights in itertools.product((0, 1), repeat=universe_size):
                for direction_weights in itertools.product((0, 1), repeat=universe_size):
                    counts["weighted_instance_count"] += 1
                    slope, intercept, optimal, intercept_optimal = \
                        finite_asymptotic_parameters(
                            transversals, base_weights, direction_weights)
                    counts["direction_optimal_transversal_total"] += len(optimal)
                    counts["intercept_optimal_transversal_total"] += len(intercept_optimal)
                    counts["multiple_direction_optimum_instance_count"] += len(optimal) > 1
                    counts["multiple_intercept_optimum_instance_count"] += \
                        len(intercept_optimal) > 1
                    counts["positive_direction_optimum_instance_count"] += slope > 0
                    counts["positive_intercept_instance_count"] += intercept > 0
                    times = sorted({Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2),
                                    Fraction(universe_size + 1),
                                    Fraction(universe_size + 2)})
                    values = [ray_value(transversals, base_weights, direction_weights, time)
                              for time in times]
                    defects = [value - slope * time
                               for value, time in zip(values, times)]
                    for value, time, defect in zip(values, times, defects):
                        require(value == min(
                            Fraction(compact.additive_cost(selected, base_weights))
                            + time * compact.additive_cost(selected, direction_weights)
                            for selected in transversals), "finite value")
                        require(Fraction(0) <= defect <= intercept,
                                (universe_size, edges, base_weights,
                                 direction_weights, time, "defect bound"))
                        counts["finite_value_check_count"] += 1
                        counts["defect_bound_check_count"] += 1
                    for first, second in zip(defects, defects[1:]):
                        require(first <= second, "nondecreasing defect")
                        counts["defect_order_check_count"] += 1
                    positive = [(time, value) for time, value in zip(times, values)
                                if time > 0]
                    for time, value in positive:
                        require(value / time >= slope, "actual slope lower bound")
                        counts["ratio_lower_bound_check_count"] += 1
                    for (first_time, first_value), (second_time, second_value) in \
                            zip(positive, positive[1:]):
                        require(first_value / first_time >= second_value / second_time,
                                "decreasing secant from zero")
                        counts["ratio_order_check_count"] += 1
                    for time in (Fraction(universe_size + 1),
                                 Fraction(universe_size + 2)):
                        value = ray_value(transversals, base_weights,
                                          direction_weights, time)
                        require(value == intercept + slope * time,
                                (universe_size, edges, base_weights,
                                 direction_weights, "late exact line"))
                        pairs = active_cost_pairs(
                            transversals, base_weights, direction_weights, time)
                        require(pairs and all(pair == (intercept, slope) for pair in pairs),
                                "late active pairs")
                        right = min(pair[1] for pair in pairs)
                        left = max(pair[1] for pair in pairs)
                        require(right == left == slope, "late one-sided slopes")
                        counts["asymptotic_value_check_count"] += 1
                        counts["asymptotic_active_set_check_count"] += 1
                        counts["asymptotic_derivative_check_count"] += 1
    counts.update({
        "universe_sizes": [1, 2, 3],
        "weight_alphabet": [0, 1],
        "late_horizon_rule": "n+1 and n+2 for integer binary finite targets",
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def line_envelope_value(intercepts, slopes, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(time >= 0 and len(intercepts) == len(slopes) and intercepts, time)
    return min(Fraction(base) + time * Fraction(slope)
               for base, slope in zip(intercepts, slopes))


def single_edge_asymptotic_certificate(intercepts, slopes) -> dict:
    """Proof-derived exact horizon for one finite edge with arbitrary parameters."""
    intercepts = tuple(map(Fraction, intercepts))
    slopes = tuple(map(Fraction, slopes))
    require(len(intercepts) == len(slopes) and intercepts, "single-edge arity")
    require(all(value >= 0 for value in intercepts + slopes), "nonnegative lines")
    slope = min(slopes)
    candidates = [index for index, value in enumerate(slopes) if value == slope]
    witness = min(candidates, key=lambda index: (intercepts[index], index))
    intercept = intercepts[witness]
    ratios = [Fraction(0)]
    for base, direction in zip(intercepts, slopes):
        if direction > slope:
            ratios.append(max(Fraction(0), (intercept - base) / (direction - slope)))
        else:
            require(base >= intercept, "direction-optimal intercept minimum")
    horizon = max(ratios)
    for time in (horizon, horizon + 1):
        require(line_envelope_value(intercepts, slopes, time)
                == intercept + slope * time, "single-edge late value")
        require(intercepts[witness] + slopes[witness] * time
                == intercept + slope * time, "witness line")
    return {
        "intercepts": [str(value) for value in intercepts],
        "slopes": [str(value) for value in slopes],
        "direction_optimum": str(slope), "asymptotic_intercept": str(intercept),
        "witness_index": witness, "activation_horizon": str(horizon),
        "strict_horizon": str(horizon + 1),
        "exact_line_at_and_after_horizon": True,
    }


def geometric_pair_asymptotic_certificate(q: Fraction, horizon: int) -> dict:
    """Link round 055's arbitrary-q pair model to its finite asymptotic line."""
    q = Fraction(q)
    require(q > 1 and type(horizon) is int and horizon >= 1, (q, horizon))
    base = q / (q - 1)
    quadratic = q ** 2 / (q ** 2 - 1)
    intercept = base + quadratic
    phase_slope = sum((q ** (-index) for index in range(horizon)), Fraction(0))
    phase_time = q ** (-horizon)
    value = base + quadratic * q ** (-2 * horizon) + phase_slope * phase_time
    gap = intercept - value
    require(gap > 0 and intercept == base + quadratic, "strict left-endpoint gap")
    return {
        "q": str(q), "phase_horizon": horizon,
        "direction_optimum": "0", "asymptotic_intercept": str(intercept),
        "phase_time": str(phase_time), "phase_value": str(value),
        "strict_gap_to_asymptote": str(gap),
        "phase_endpoint": "left",
        "unique_direction_optimal_transversal": "all_right",
        "eventual_asymptote_attained": True,
        "infinite_set_enumerated": False,
    }


def single_edge_and_pair_audit() -> dict:
    families = (
        ((0, 1, 4), (3, 1, 0)),
        ((2, 0, 5), (1, 1, 1)),
        ((3, 1, 4, 0), (0, 2, 2, 2)),
        ((0,), (0,)),
        ((Fraction(1, 3), Fraction(5, 2), Fraction(7, 5)),
         (Fraction(3, 2), Fraction(1, 2), Fraction(1, 2))),
    )
    rows = [single_edge_asymptotic_certificate(*family) for family in families]
    geometric = [geometric_pair_asymptotic_certificate(q, horizon)
                 for q, horizon in ((Fraction(2), 1), (Fraction(2), 5),
                                    (Fraction(3, 2), 3), (Fraction(5), 4),
                                    (Fraction(4, 3), 6))]
    require(all(Fraction(row["strict_gap_to_asymptote"]) > 0
                for row in geometric), "strict geometric gaps")
    return {
        "single_edge_certificate_count": len(rows),
        "single_edge_certificates": rows,
        "geometric_pair_certificate_count": len(geometric),
        "geometric_pair_certificates": geometric,
        "previous_round_claim_reproved_as_new": False,
        "previous_round_claim_used_only_as_application": True,
        "violation_count": 0,
    }


def divergent_left_cost(index: int, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(type(index) is int and index >= 0 and time >= 0, (index, time))
    return (1 + time) * Fraction(1, 1 << (index + 1))


def divergent_prefix_value(horizon: int, time: Fraction) -> Fraction:
    """Exact finite prefix of the infinite-intercept pair value."""
    time = Fraction(time)
    require(type(horizon) is int and horizon >= 0 and time >= 0, (horizon, time))
    return sum((min(divergent_left_cost(index, time), Fraction(1))
                for index in range(horizon)), Fraction(0))


def divergent_prefix_direct(horizon: int, time: Fraction) -> Fraction:
    """Finite binary-transversal enumeration, separately auditing the prefix formula."""
    time = Fraction(time)
    require(type(horizon) is int and horizon >= 0 and time >= 0, (horizon, time))
    values = []
    for mask in range(1 << horizon):
        total = Fraction(0)
        for index in range(horizon):
            left = divergent_left_cost(index, time)
            total += left if mask & (1 << index) else Fraction(1)
        values.append(total)
    return min(values)


def divergent_value_band(horizon: int, time: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """prefix <= F(t) <= prefix+(1+t)2^(-horizon), with exact width."""
    prefix = divergent_prefix_value(horizon, time)
    tail = (1 + Fraction(time)) * Fraction(1, 1 << horizon)
    return prefix, prefix + tail, tail


def divergent_saturation_certificate(horizon: int) -> dict:
    """At t=2^N-1, the first N terms saturate and N<=F(t)<=N+1."""
    require(type(horizon) is int and horizon >= 1, horizon)
    time = Fraction((1 << horizon) - 1)
    lower, upper, width = divergent_value_band(horizon, time)
    require(lower == horizon and upper == horizon + 1 and width == 1,
            (horizon, lower, upper, width))
    ratio_bound = Fraction(horizon + 1, (1 << horizon) - 1)
    require(ratio_bound == upper / time, "saturation ratio bound")
    return {
        "horizon": horizon, "time": str(time),
        "value_lower_bound": str(lower), "value_upper_bound": str(upper),
        "band_width": str(width), "ratio_upper_bound": str(ratio_bound),
        "first_n_terms_saturated": True,
    }


def cutoff_transversal_certificate(cutoff: int) -> dict:
    """Choose right on n<K and left on n>=K; both sums are closed forms."""
    require(type(cutoff) is int and cutoff >= 0, cutoff)
    direction = Fraction(1, 1 << cutoff)
    base = cutoff + direction
    # Finite geometric prefixes plus the stated tail reproduce the same totals.
    prefix_size = cutoff + 5
    finite_base = sum((Fraction(1) if index < cutoff
                       else Fraction(1, 1 << (index + 1))
                       for index in range(prefix_size)), Fraction(0))
    finite_direction = sum((Fraction(0) if index < cutoff
                            else Fraction(1, 1 << (index + 1))
                            for index in range(prefix_size)), Fraction(0))
    remaining_tail = Fraction(1, 1 << prefix_size)
    require(finite_base + remaining_tail == base
            and finite_direction + remaining_tail == direction,
            "cutoff geometric tail")
    return {
        "cutoff": cutoff, "base_cost": str(base), "direction_cost": str(direction),
        "base_cost_finite": True, "direction_cost_positive": direction > 0,
        "direction_cost_tends_to_zero_symbolically": True,
        "base_cost_diverges_symbolically": True,
        "infinite_set_enumerated": False,
    }


def symbolic_infinite_intercept_audit() -> dict:
    direct_checks = 0
    for horizon in range(6):
        for time in map(Fraction, (0, "1/2", 1, 3, 7)):
            require(divergent_prefix_value(horizon, time)
                    == divergent_prefix_direct(horizon, time),
                (horizon, time, "prefix direct optimum"))
            direct_checks += 1
    band_checks = 0
    for horizon in range(1, 11):
        for time in map(Fraction, (0, "1/2", 3, 15)):
            lower, upper, width = divergent_value_band(horizon, time)
            require(lower <= upper and width == upper - lower
                    and width == (1 + time) * Fraction(1, 1 << horizon),
                    "infinite tail band")
            band_checks += 1
    saturation = [divergent_saturation_certificate(horizon)
                  for horizon in range(1, 9)]
    cutoffs = [cutoff_transversal_certificate(cutoff)
               for cutoff in (0, 1, 2, 5, 12)]
    require(all(Fraction(row["value_lower_bound"]) == row["horizon"]
                for row in saturation), "unbounded lower certificates")
    require(all(Fraction(row["direction_cost"]) > 0 for row in cutoffs),
            "positive finite-w directions")
    return {
        "pair_edge_rule": "w(a_n)=v(a_n)=2^(-n-1), w(b_n)=1, v(b_n)=0",
        "direction_is_ell_one": True, "base_is_ell_one": False,
        "finite_ray_feasible_by_all_left": True,
        "global_direction_optimum": "0",
        "unique_direction_optimal_transversal": "all_right",
        "direction_optimal_base_cost": "infinity",
        "asymptotic_intercept": "infinity",
        "actual_asymptotic_slope": "0",
        "value_diverges": True,
        "value_over_time_tends_to_zero": True,
        "one_sided_derivatives_tend_to_zero": True,
        "prefix_direct_check_count": direct_checks,
        "value_band_check_count": band_checks,
        "saturation_certificate_count": len(saturation),
        "maximum_saturation_horizon": max(row["horizon"] for row in saturation),
        "saturation_certificates": saturation,
        "cutoff_certificate_count": len(cutoffs),
        "cutoff_certificates": cutoffs,
        "infinite_sets_enumerated": False,
        "finite_prefixes_replace_general_proof": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_transversal_audit()
    certificates = single_edge_and_pair_audit()
    divergent = symbolic_infinite_intercept_audit()
    return {
        "exact_asymptotic_defect": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "every_finite_time_optimum_attained": True,
            "global_direction_optimum_attained": True,
            "defect_nonnegative_and_nondecreasing": True,
            "defect_limit_equals_direction_optimal_base_infimum": True,
            "extended_infinite_intercept_covered": True,
            "finite_intercept_gives_exact_affine_asymptote": True,
            "infinite_intercept_forces_defect_to_diverge": True,
            "one_sided_derivatives_converge_to_actual_slope": True,
            "finite_intercept_implies_actual_slope_equals_global_direction_optimum": True,
            "ell_one_base_and_direction_imply_finite_intercept": True,
            "finite_essential_basis_required": False,
            "finite_time_asymptote_activation_claimed_in_general": False,
        },
        "infinite_intercept_boundary": {
            "all_actual_edges_have_size_two": True,
            "direction_is_ell_one": True,
            "base_is_ell_one": False,
            "every_finite_time_value_finite_and_attained": True,
            "actual_slope_equals_global_direction_optimum_zero": True,
            "unique_direction_optimum_has_infinite_base_cost": True,
            "value_diverges_despite_zero_asymptotic_slope": True,
            "finite_affine_asymptote_at_global_direction_slope_exists": False,
        },
        "finite_transversal_audit": finite,
        "single_edge_and_pair_audit": certificates,
        "symbolic_infinite_intercept_audit": divergent,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "arbitrary_concave_function_representation_classified": False,
            "complete_optimal_set_horizon_stability_classification": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": (finite["violation_count"]
                            + certificates["violation_count"]
                            + divergent["violation_count"]),
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.asymptotic-transversal-line.witness.v1",
        "round": 56, "claim_ids": ["B01-T153", "B01-T154"],
        "claims": [
            "On an arbitrary nonempty ground set with finite actual edges and extended nonnegative costs, assume one transversal has both finite base and direction costs. Every finite-time optimum and the global direction optimum lambda are attained. Put beta equal to the infimum of base costs on direction-optimal transversals, allowing infinity. The defect G(t)=F(t)-lambda*t is nonnegative and nondecreasing, and its exact extended limit is beta: monotonicity follows by inserting a t-optimal transversal at an earlier time, while a compact subnet rules out a finite limit below beta, including when beta is infinite. If beta is finite then 0<=G(t)<=beta, G increases to beta, the affine line lambda*t+beta is the exact asymptote, and both one-sided derivatives tend to lambda. In general both derivatives tend to the actual slope L=lim F(t)/t>=lambda. Ell-one base and direction data imply finite beta without any finite essential basis.",
            "On disjoint pair edges set w(a_n)=v(a_n)=2^(-n-1), w(b_n)=1 and v(b_n)=0. The all-left transversal makes every finite-time value finite and attainable, v is ell-one but w is not, and F(t) is the sum of min((1+t)2^(-n-1),1). The unique direction-optimal transversal is all-right, so lambda=0 but beta=infinity. For every N, t>=2^N-1 gives F(t)>=N, while F(t)<=N+(1+t)2^(-N) gives F(t)/t tending to zero. Thus the actual and global direction slopes agree at zero yet the defect diverges and no finite intercept exists. Cutoff transversals have finite base cost K+2^(-K) and direction cost 2^(-K), explaining the nonattainment exactly.",
        ],
        "main_module": "src/typeb/transport/branch01_asymptotic_transversal_line.py",
        "independent_verifier": "测试/只读分支01第056轮渐近线验证.py",
        "theorem": "文档/分支01/定理/横超射线值的精确渐近线与无限截距边界.md",
        "previous_round_witness": "见证/运输/branch01-countable-kink-realization.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived finite-line horizons, pair formulas, prefix bands and geometric cutoff certificates are constructed. Finite hypergraphs and finite binary transversals are separately named audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.asymptotic-transversal-line.witness.v1", "schema")
    require(payload["round"] == 56
            and payload["claim_ids"] == ["B01-T153", "B01-T154"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 56, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "weighted_instance_count": payload["result"]["finite_transversal_audit"][
            "weighted_instance_count"],
        "saturation_certificate_count": payload["result"][
            "symbolic_infinite_intercept_audit"]["saturation_certificate_count"],
        "cutoff_certificate_count": payload["result"][
            "symbolic_infinite_intercept_audit"]["cutoff_certificate_count"],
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
