"""Branch 01 round 057: actual slope and secondary intercept.

The arbitrary-ground-set proof is in this round's theorem document.  Finite
extended-weight hypergraphs are separately named audits.  Infinite binary-edge
models use only proof-derived transversal rules, prefix bands and geometric tails.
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
WITNESS = ROOT / "见证/运输/branch01-actual-slope-intercept.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "520fb83f09c585c082a926b112bddad389fa0f7ad751997ea689b15f6db0de3b"
)
INFINITE = None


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


def extended_cost(selected, weights):
    """None is the internal +infinity marker; finite costs stay exact."""
    total = Fraction(0)
    for vertex in selected:
        weight = weights[vertex]
        require(weight is INFINITE or Fraction(weight) >= 0, (vertex, weight))
        if weight is INFINITE:
            return INFINITE
        total += Fraction(weight)
    return total


def line_cost(base, direction, time: Fraction):
    """Evaluate base+time*direction with the measure convention 0*infinity=0."""
    time = Fraction(time)
    require(time >= 0, time)
    if base is INFINITE or (time > 0 and direction is INFINITE):
        return INFINITE
    return base + time * (Fraction(0) if direction is INFINITE else direction)


def extended_minimum(values):
    finite = [value for value in values if value is not INFINITE]
    return min(finite) if finite else INFINITE


def cost_rows(transversals, base_weights, direction_weights):
    return tuple((selected, extended_cost(selected, base_weights),
                  extended_cost(selected, direction_weights))
                 for selected in transversals)


def ray_value(rows, time: Fraction) -> Fraction:
    """Direct finite-target value under the two-cost finite feasibility hypothesis."""
    time = Fraction(time)
    require(time >= 0 and rows, time)
    value = extended_minimum(line_cost(base, direction, time)
                             for _, base, direction in rows)
    require(value is not INFINITE, "a two-cost finite transversal is required")
    return value


def actual_parameters(rows):
    """Compute lambda,beta,eta,gamma and the proof-derived exact late horizon."""
    require(any(base is not INFINITE and direction is not INFINITE
                for _, base, direction in rows), "finite ray feasibility")
    global_slope = min(direction for _, _, direction in rows
                       if direction is not INFINITE)
    global_intercept = extended_minimum(
        base for _, base, direction in rows if direction == global_slope)
    actual_slope = min(direction for _, base, direction in rows
                       if base is not INFINITE and direction is not INFINITE)
    secondary_intercept = extended_minimum(
        base for _, base, direction in rows
        if base is not INFINITE and direction == actual_slope)
    # Finite targets attain eta on a finite-base transversal.  Infinite models do
    # not inherit this inference and are handled only by their symbolic proofs.
    require(secondary_intercept is not INFINITE, "finite-target eta attainment")
    horizon = Fraction(0)
    for _, base, direction in rows:
        if base is INFINITE or direction is INFINITE:
            continue
        require(direction >= actual_slope, "actual slope minimum")
        if direction == actual_slope:
            require(base >= secondary_intercept, "secondary intercept minimum")
        else:
            horizon = max(horizon, Fraction(0),
                          (secondary_intercept - base) / (direction - actual_slope))
    return (global_slope, global_intercept, actual_slope,
            secondary_intercept, horizon)


def active_cost_pairs(rows, time: Fraction):
    time = Fraction(time)
    value = ray_value(rows, time)
    return tuple(sorted({(base, direction) for _, base, direction in rows
                         if base is not INFINITE and direction is not INFINITE
                         and line_cost(base, direction, time) == value}))


def finite_extended_audit() -> dict:
    """Exhaustive finite extended-weight targets only; not the general proof."""
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "empty_hypergraph_count": 0,
        "extended_weighted_instance_count": 0,
        "finite_ray_feasible_instance_count": 0,
        "infeasible_instance_count": 0,
        "feasible_transversal_total": 0,
        "global_direction_optimal_transversal_total": 0,
        "actual_slope_optimal_transversal_total": 0,
        "infinite_global_intercept_instance_count": 0,
        "strict_slope_gap_instance_count": 0,
        "positive_actual_slope_instance_count": 0,
        "positive_secondary_intercept_instance_count": 0,
        "finite_value_check_count": 0,
        "secondary_defect_bound_check_count": 0,
        "secondary_defect_order_check_count": 0,
        "global_defect_identity_check_count": 0,
        "ratio_lower_bound_check_count": 0,
        "ratio_order_check_count": 0,
        "late_actual_line_check_count": 0,
        "late_active_set_check_count": 0,
        "parameter_relation_check_count": 0,
        "violation_count": 0,
    }
    alphabet = (Fraction(0), Fraction(1), INFINITE)
    for universe_size in (1, 2, 3):
        counts["universe_size_total"] += universe_size
        subsets = compact.bitmask_subsets(universe_size)
        for edges in compact.bitmask_hypergraphs(universe_size):
            counts["hypergraph_count"] += 1
            counts["empty_hypergraph_count"] += not edges
            transversals = tuple(selected for selected in subsets
                                 if compact.hits_all(selected, edges))
            for base_weights in itertools.product(alphabet, repeat=universe_size):
                for direction_weights in itertools.product(alphabet, repeat=universe_size):
                    counts["extended_weighted_instance_count"] += 1
                    rows = cost_rows(transversals, base_weights, direction_weights)
                    if not any(base is not INFINITE and direction is not INFINITE
                               for _, base, direction in rows):
                        counts["infeasible_instance_count"] += 1
                        continue
                    counts["finite_ray_feasible_instance_count"] += 1
                    counts["feasible_transversal_total"] += len(rows)
                    (global_slope, global_intercept, actual_slope,
                     secondary_intercept, horizon) = actual_parameters(rows)
                    counts["global_direction_optimal_transversal_total"] += sum(
                        direction == global_slope for _, _, direction in rows)
                    counts["actual_slope_optimal_transversal_total"] += sum(
                        base is not INFINITE and direction == actual_slope
                        for _, base, direction in rows)
                    counts["infinite_global_intercept_instance_count"] += \
                        global_intercept is INFINITE
                    counts["strict_slope_gap_instance_count"] += \
                        actual_slope > global_slope
                    counts["positive_actual_slope_instance_count"] += actual_slope > 0
                    counts["positive_secondary_intercept_instance_count"] += \
                        secondary_intercept > 0
                    # On finite targets, an infinite beta is exactly the strict-gap
                    # regime.  Round 056 supplies the infinite-ground-set distinction.
                    require((global_intercept is INFINITE)
                            == (actual_slope > global_slope),
                            "finite-target slope-gap relation")
                    if actual_slope == global_slope:
                        require(secondary_intercept == global_intercept,
                                "eta=lambda gives gamma=beta")
                    else:
                        require(global_intercept is INFINITE,
                                "strict gap forces infinite beta")
                    counts["parameter_relation_check_count"] += 1
                    times = sorted({Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2),
                                    horizon, horizon + 1})
                    values = [ray_value(rows, time) for time in times]
                    defects = [value - actual_slope * time
                               for value, time in zip(values, times)]
                    for value, time, defect in zip(values, times, defects):
                        direct = extended_minimum(
                            line_cost(base, direction, time)
                            for _, base, direction in rows)
                        require(value == direct, "extended finite value")
                        require(Fraction(0) <= defect <= secondary_intercept,
                                (universe_size, edges, base_weights,
                                 direction_weights, time, "secondary defect bound"))
                        global_defect = value - global_slope * time
                        require(global_defect
                                == defect + (actual_slope - global_slope) * time,
                                "two-level defect identity")
                        counts["finite_value_check_count"] += 1
                        counts["secondary_defect_bound_check_count"] += 1
                        counts["global_defect_identity_check_count"] += 1
                    for first, second in zip(defects, defects[1:]):
                        require(first <= second, "nondecreasing secondary defect")
                        counts["secondary_defect_order_check_count"] += 1
                    positive = [(time, value) for time, value in zip(times, values)
                                if time > 0]
                    for time, value in positive:
                        require(value / time >= actual_slope, "actual slope lower bound")
                        counts["ratio_lower_bound_check_count"] += 1
                    for (first_time, first_value), (second_time, second_value) in \
                            zip(positive, positive[1:]):
                        require(first_value / first_time >= second_value / second_time,
                                "decreasing secant from zero")
                        counts["ratio_order_check_count"] += 1
                    # At t=0 an infinite direction contributes zero; the crossing
                    # horizon is a positive-time statement.  Check two strictly
                    # positive late times so a zero horizon cannot confuse 0*infinity.
                    for time in (horizon + 1, horizon + 2):
                        require(ray_value(rows, time)
                                == secondary_intercept + actual_slope * time,
                                "late exact actual-slope line")
                        counts["late_actual_line_check_count"] += 1
                    pairs = active_cost_pairs(rows, horizon + 1)
                    require(pairs and all(pair == (secondary_intercept, actual_slope)
                                          for pair in pairs), "strict late active pairs")
                    counts["late_active_set_check_count"] += 1
    counts.update({
        "universe_sizes": [1, 2, 3],
        "weight_alphabet": [0, 1, "infinity"],
        "late_horizon_rule": "positive-time crossing bound; check horizon+1 and horizon+2",
        "finite_eta_attainment_not_exported_to_infinite_models": True,
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def divergent_left_cost(index: int, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(type(index) is int and index >= 0 and time >= 0, (index, time))
    return (1 + time) * Fraction(1, 1 << (index + 1))


def divergent_prefix_value(horizon: int, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(type(horizon) is int and horizon >= 0 and time >= 0, (horizon, time))
    return sum((min(divergent_left_cost(index, time), Fraction(1))
                for index in range(horizon)), Fraction(0))


def divergent_prefix_direct(horizon: int, time: Fraction) -> Fraction:
    """Finite left/right product audit of the pair-prefix formula."""
    time = Fraction(time)
    require(type(horizon) is int and horizon >= 0 and time >= 0, (horizon, time))
    values = []
    for mask in range(1 << horizon):
        total = Fraction(0)
        for index in range(horizon):
            total += (divergent_left_cost(index, time)
                      if mask & (1 << index) else Fraction(1))
        values.append(total)
    return min(values)


def combined_value_band(base: Fraction, gap: Fraction, horizon: int,
                        time: Fraction):
    """Proof-derived band for a+c*t+D(t), without enumerating infinite sets."""
    base = Fraction(base)
    gap = Fraction(gap)
    time = Fraction(time)
    require(base >= 0 and gap > 0 and type(horizon) is int and horizon >= 1
            and time >= 0, (base, gap, horizon, time))
    lower = base + gap * time + divergent_prefix_value(horizon, time)
    width = (1 + time) * Fraction(1, 1 << horizon)
    return lower, lower + width, width


def shared_center_certificate(base: Fraction, gap: Fraction) -> dict:
    """Symbolic infinite binary-edge star; a,c are rational audit instances."""
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0, (base, gap))
    for time in map(Fraction, (0, "1/3", 1, 2, 7)):
        require(base + gap * time - gap * time == base,
                "constant secondary defect")
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "global_direction_optimum": "0",
        "global_intercept": "infinity",
        "actual_slope": str(gap), "secondary_intercept": str(base),
        "ray_value_rule": "a+c*t",
        "global_defect_rule": "a+c*t",
        "secondary_defect_rule": "a",
        "unique_finite_cost_minimizer": "center_singleton",
        "global_direction_optimal_transversal": "all_leaves",
        "all_actual_edges_have_size_two": True,
        "direction_is_ell_one": True, "base_is_ell_one": False,
        "strict_slope_gap": True, "infinite_set_enumerated": False,
    }


def combined_saturation_certificate(base: Fraction, gap: Fraction,
                                    horizon: int) -> dict:
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0 and type(horizon) is int and horizon >= 1,
            (base, gap, horizon))
    time = Fraction((1 << horizon) - 1)
    lower, upper, width = combined_value_band(base, gap, horizon, time)
    require(lower == base + gap * time + horizon
            and upper == base + gap * time + horizon + 1 and width == 1,
            (base, gap, horizon, lower, upper, width))
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "horizon": horizon, "time": str(time),
        "value_lower_bound": str(lower), "value_upper_bound": str(upper),
        "secondary_defect_lower_bound": str(base + horizon),
        "band_width": str(width),
        "ratio_upper_bound": str(upper / time),
        "first_n_pair_terms_saturated": True,
    }


def combined_cutoff_certificate(base: Fraction, gap: Fraction,
                                cutoff: int) -> dict:
    base = Fraction(base)
    gap = Fraction(gap)
    require(base >= 0 and gap > 0 and type(cutoff) is int and cutoff >= 0,
            (base, gap, cutoff))
    tail = Fraction(1, 1 << cutoff)
    total_base = base + cutoff + tail
    total_direction = gap + tail
    prefix_size = cutoff + 5
    finite_base = base + sum((Fraction(1) if index < cutoff
                              else Fraction(1, 1 << (index + 1))
                              for index in range(prefix_size)), Fraction(0))
    finite_direction = gap + sum((Fraction(0) if index < cutoff
                                  else Fraction(1, 1 << (index + 1))
                                  for index in range(prefix_size)), Fraction(0))
    remaining_tail = Fraction(1, 1 << prefix_size)
    require(finite_base + remaining_tail == total_base
            and finite_direction + remaining_tail == total_direction,
            "combined cutoff geometric tails")
    return {
        "base_parameter": str(base), "gap_parameter": str(gap),
        "cutoff": cutoff, "base_cost": str(total_base),
        "direction_cost": str(total_direction),
        "base_cost_finite": True,
        "direction_excess_over_actual_slope": str(tail),
        "direction_excess_positive": tail > 0,
        "direction_excess_tends_to_zero_symbolically": True,
        "exact_actual_slope_with_finite_base_attained": False,
        "infinite_set_enumerated": False,
    }


def infinite_strict_gap_audit() -> dict:
    parameters = ((0, 1), (2, 3), (Fraction(1, 2), Fraction(5, 7)),
                  (4, Fraction(1, 3)), (0, Fraction(7, 2)))
    stars = [shared_center_certificate(*pair) for pair in parameters]
    direct_checks = 0
    for horizon in range(6):
        for time in map(Fraction, (0, "1/2", 1, 3, 7)):
            require(divergent_prefix_value(horizon, time)
                    == divergent_prefix_direct(horizon, time),
                    (horizon, time, "pair prefix direct optimum"))
            direct_checks += 1
    combined_parameters = ((0, 1), (2, Fraction(3, 2)),
                           (Fraction(1, 2), Fraction(5, 7)))
    band_checks = 0
    for base, gap in combined_parameters:
        for horizon in range(1, 6):
            for time in map(Fraction, (0, 2, 15)):
                lower, upper, width = combined_value_band(base, gap, horizon, time)
                require(lower <= upper and width == upper - lower
                        and width == (1 + time) * Fraction(1, 1 << horizon),
                        "combined infinite tail band")
                band_checks += 1
    saturation = [combined_saturation_certificate(0, 1, horizon)
                  for horizon in range(1, 9)]
    cutoffs = [combined_cutoff_certificate(base, gap, cutoff)
               for base, gap in combined_parameters
               for cutoff in (0, 1, 2, 5, 12)]
    require(all(Fraction(row["secondary_defect_lower_bound"]) == row["horizon"]
                for row in saturation), "unbounded secondary defect")
    require(all(Fraction(row["direction_excess_over_actual_slope"]) > 0
                for row in cutoffs), "positive actual-slope excess")
    return {
        "shared_center_certificate_count": len(stars),
        "shared_center_certificates": stars,
        "combined_model_value_rule": "a+c*t+D(t)",
        "combined_global_direction_optimum": "0",
        "combined_global_intercept": "infinity",
        "combined_actual_slope": "c",
        "combined_secondary_intercept": "infinity",
        "combined_secondary_defect_rule": "a+D(t)",
        "combined_direction_is_ell_one": True,
        "combined_base_is_ell_one": False,
        "prefix_direct_check_count": direct_checks,
        "combined_value_band_check_count": band_checks,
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
    finite = finite_extended_audit()
    infinite = infinite_strict_gap_audit()
    return {
        "actual_slope_and_secondary_intercept": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "actual_slope_equals_finite_base_direction_infimum": True,
            "secondary_defect_nonnegative_and_nondecreasing": True,
            "secondary_defect_limit_equals_finite_base_eta_optimal_base_infimum": True,
            "secondary_intercept_attained_when_finite": True,
            "finite_secondary_intercept_gives_exact_affine_asymptote": True,
            "infinite_secondary_intercept_is_sublinear": True,
            "one_sided_derivatives_converge_to_actual_slope": True,
            "eta_equals_lambda_implies_gamma_equals_beta": True,
            "strict_slope_gap_implies_infinite_global_intercept": True,
            "round056_formula_included_as_special_case": True,
            "finite_essential_basis_required": False,
            "finite_time_asymptote_activation_claimed_in_general": False,
        },
        "strict_slope_gap_boundaries": {
            "all_actual_edges_have_size_two": True,
            "strict_gap_with_arbitrary_finite_secondary_intercept": True,
            "strict_gap_with_infinite_secondary_intercept": True,
            "global_direction_optimum_zero": True,
            "actual_slope_arbitrary_positive_c": True,
            "finite_secondary_intercept_arbitrary_nonnegative_a": True,
            "direction_is_ell_one": True,
            "base_is_ell_one": False,
            "every_finite_time_value_finite_and_attained": True,
            "finite_affine_asymptote_at_global_direction_slope_exists": False,
        },
        "finite_extended_audit": finite,
        "infinite_strict_gap_audit": infinite,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "arbitrary_concave_function_representation_classified": False,
            "complete_optimal_set_horizon_stability_classification": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + infinite["violation_count"],
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.actual-slope-intercept.witness.v1",
        "round": 57, "claim_ids": ["B01-T155", "B01-T156"],
        "claims": [
            "On an arbitrary nonempty ground set with finite actual edges and extended nonnegative costs, assume one transversal has both finite base and direction costs. Let eta be the infimum of direction costs over transversals with finite base cost, and let gamma be the infimum of base costs over those finite-base transversals having direction cost exactly eta, allowing infinity. The actual slope L=lim F(t)/t equals eta and both one-sided derivatives tend to eta. H(t)=F(t)-eta*t is nonnegative, nondecreasing and has exact extended limit gamma. The proof uses a bounded compact subnet and uses finite base cost at the cluster point to recover the reverse direction bound. Finite gamma gives the exact affine asymptote eta*t+gamma; infinite gamma still gives H(t)=o(t). Eta=lambda implies gamma=beta in round 056, while eta>lambda forces beta=infinity.",
            "For arbitrary real a>=0 and c>0, binary edges {x,b_n} with w(x)=a, v(x)=c, w(b_n)=1 and v(b_n)=0 give lambda=0, beta=infinity, eta=c, gamma=a and F(t)=a+c*t. Adding a disjoint copy of round 056's divergent pair model gives F(t)=a+c*t+D(t), hence the same strict slope gap but gamma=infinity. Cutoff transversals have finite base a+K+2^(-K) and direction c+2^(-K), so they approach but cannot attain eta with finite base. Thus strict slope gaps are compatible with both finite and infinite secondary intercepts.",
        ],
        "main_module": "src/typeb/transport/branch01_actual_slope_intercept.py",
        "independent_verifier": "测试/只读分支01第057轮实际斜率验证.py",
        "theorem": "文档/分支01/定理/横超射线值的实际斜率与二级截距公式.md",
        "previous_round_witness": "见证/运输/branch01-asymptotic-transversal-line.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived extended-cost rules, finite-line parameters, shared-center classifications, pair formulas, prefix bands and geometric cutoff certificates are constructed. Finite hypergraphs and finite extended-weight transversals are separately named audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.actual-slope-intercept.witness.v1", "schema")
    require(payload["round"] == 57
            and payload["claim_ids"] == ["B01-T155", "B01-T156"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 57, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "finite_ray_feasible_instance_count": payload["result"]["finite_extended_audit"][
            "finite_ray_feasible_instance_count"],
        "strict_slope_gap_instance_count": payload["result"]["finite_extended_audit"][
            "strict_slope_gap_instance_count"],
        "saturation_certificate_count": payload["result"][
            "infinite_strict_gap_audit"]["saturation_certificate_count"],
        "cutoff_certificate_count": payload["result"][
            "infinite_strict_gap_audit"]["cutoff_certificate_count"],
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
