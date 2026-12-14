"""Branch 01 round 061: approximate visible hierarchy and relative-gap boundary.

The general theorem is proved in the theorem document.  Finite targets are a
separately named exhaustive audit.  The infinite two-arm model uses only
proof-derived phase, gap and residual certificates; no infinite set is
enumerated.  No saved target, solver, witness fitting or coefficient search is
used by the ordinary construction.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_actual_slope_intercept as secondary
from . import branch01_compact_optimal_transversal as compact
from . import branch01_secondary_visible_cluster as previous

require = compact.require
VerificationError = compact.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-approximate-visible-hierarchy.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "36c56fa3f48b66a0253fafab9f79cb2549b474e90a3032802758022d910b45ec"
)
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))
MODEL_CONFIGURATIONS = (
    (Fraction(0), Fraction(1)),
    (Fraction(2), Fraction(3)),
    (Fraction(1, 2), Fraction(5, 7)),
    (Fraction(4), Fraction(1, 3)),
    (Fraction(0), Fraction(7, 2)),
    (Fraction(3), Fraction(2)),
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


def finite_approximation_audit() -> dict:
    """Exhaust all hypergraphs and nine cost pairs per vertex up to size three."""
    counts = {
        "system_count": 0,
        "subset_cost_evaluation_count": 0,
        "transversal_total": 0,
        "late_value_check_count": 0,
        "late_gap_identity_check_count": 0,
        "late_exact_activation_check_count": 0,
        "constant_sequence_level_check_count": 0,
        "secondary_optimal_total": 0,
        "relative_gap_outside_secondary_total": 0,
        "strict_zero_one_system_count": 0,
        "violation_count": 0,
    }
    level_totals = {str(level): 0 for level in LEVELS}
    for size in (1, 2, 3):
        subsets = compact.bitmask_subsets(size)
        hypergraphs = compact.bitmask_hypergraphs(size)
        for edges in hypergraphs:
            for flat_weights in itertools.product(range(3), repeat=2 * size):
                base_weights = tuple(Fraction(x) for x in flat_weights[:size])
                direction_weights = tuple(Fraction(x) for x in flat_weights[size:])
                all_costs = {}
                for selected in subsets:
                    all_costs[selected] = (
                        sum((base_weights[i] for i in selected), Fraction(0)),
                        sum((direction_weights[i] for i in selected), Fraction(0)),
                    )
                    counts["subset_cost_evaluation_count"] += 1
                rows = tuple(
                    (selected, all_costs[selected][0], all_costs[selected][1])
                    for selected in subsets if compact.hits_all(selected, edges)
                )
                require(rows, (size, edges, "empty set always hits the empty hypergraph"))
                counts["system_count"] += 1
                counts["transversal_total"] += len(rows)
                (_, _, eta, gamma, horizon) = secondary.actual_parameters(rows)
                times = (horizon + 1, horizon + 2)
                values = tuple(secondary.ray_value(rows, time) for time in times)
                for time, value in zip(times, values):
                    require(value == gamma + eta * time,
                            (size, time, "late secondary line"))
                    counts["late_value_check_count"] += 1
                strict_zero_one = False
                for selected, base, direction in rows:
                    gaps = tuple(base + time * direction - value
                                 for time, value in zip(times, values))
                    if direction == eta:
                        require(gaps[0] == gaps[1] == base - gamma,
                                (size, selected, "constant late gap"))
                        if base > gamma:
                            counts["relative_gap_outside_secondary_total"] += 1
                        if gamma < base <= gamma + 1:
                            strict_zero_one = True
                    else:
                        require(direction > eta
                                and gaps[1] - gaps[0] == direction - eta,
                                (size, selected, "linearly divergent late gap"))
                    counts["late_gap_identity_check_count"] += 1
                    exact_at_late_time = direction == eta and base == gamma
                    for time, value in zip(times, values):
                        require((base + time * direction == value) == exact_at_late_time,
                                (size, selected, time, "late exact activation"))
                        counts["late_exact_activation_check_count"] += 1
                    counts["secondary_optimal_total"] += exact_at_late_time
                    for level in LEVELS:
                        constant_admissible = (direction == eta
                                               and base - gamma <= level)
                        region_member = (direction == eta
                                         and base <= gamma + level)
                        require(constant_admissible == region_member,
                                (size, selected, level, "constant-sequence level"))
                        counts["constant_sequence_level_check_count"] += 1
                        level_totals[str(level)] += region_member
                counts["strict_zero_one_system_count"] += strict_zero_one
    counts.update({
        "system_count_by_universe_size": {"1": 18, "2": 648, "3": 93312},
        "hypergraph_count_without_weights": 138,
        "weight_pairs_per_vertex": 9,
        "level_transversal_total": level_totals,
        "late_times_rule": "t1=horizon+1,t2=horizon+2 with the proof-derived finite horizon",
        "constant_sequence_gap_rule": "eta level: w-gamma; higher direction: unbounded linear growth",
        "finite_enumeration_replaces_general_proof": False,
        "finite_results_exported_to_infinite_models": False,
    })
    require(counts["system_count"] == 93978, counts["system_count"])
    require(counts["subset_cost_evaluation_count"] == 749124,
            counts["subset_cost_evaluation_count"])
    return counts


def secondary_gap(time: Fraction) -> Fraction:
    """Constant secondary minimizer gap (gamma-H(t)) in the two-arm model."""
    time = Fraction(time)
    require(time >= 0, time)
    return 1 - previous.closed_pair_defect("B", time)


def augmented_gap(time: Fraction) -> Fraction:
    """Gap after adding one zero-direction, unit-base center-star leaf."""
    return secondary_gap(time) + 1


def phase_gap_certificate(time: Fraction) -> dict:
    time = Fraction(time)
    require(time >= 0, time)
    phase = previous.phase_index("B", time)
    defect = previous.closed_pair_defect("B", time)
    residual = 1 - defect
    source = previous.closed_form_certificate("B", time)
    require(source["distance_to_limit"] == str(residual),
            (time, "previous geometric-tail certificate"))
    if phase == 0:
        require(time < 3 and residual == Fraction(3, 4) - time / 6,
                (time, "initial-phase residual"))
        require(Fraction(1, 4) < residual <= Fraction(3, 4),
                (time, residual, "initial residual band"))
        lower, upper = Fraction(1, 4), Fraction(3, 4)
    else:
        require(3 * (1 << (phase - 1)) <= time < 3 * (1 << phase),
                (time, phase, "B phase interval"))
        lower = Fraction(1, 1 << (phase + 2))
        upper = Fraction(1, 1 << (phase + 1))
        require(lower < residual <= upper,
                (time, phase, residual, lower, upper, "noninitial residual band"))
    require(residual > 0 and augmented_gap(time) == residual + 1,
            (time, "hidden and augmented gap identities"))
    return {
        "time": str(time), "phase": phase,
        "pair_defect_value": str(defect),
        "hidden_secondary_gap": str(residual),
        "augmented_gap": str(residual + 1),
        "augmented_relative_gap": None if time == 0 else str((residual + 1) / time),
        "residual_lower_bound": str(lower), "residual_upper_bound": str(upper),
        "lower_strict": True, "upper_attained_at_phase_left_endpoint": phase >= 1,
        "geometric_tail_certificate_replayed": True,
        "infinite_set_enumerated": False,
    }


def vanishing_bound_certificate(epsilon: Fraction) -> dict:
    """Proof-derived uniform phase bound for residual and augmented excess."""
    epsilon = Fraction(epsilon)
    require(epsilon > 0, epsilon)
    if epsilon >= Fraction(3, 4):
        phase, start, bound = 0, Fraction(0), Fraction(3, 4)
        sample_times = (Fraction(0), Fraction(1), Fraction(3), Fraction(12))
    else:
        phase = 1
        while Fraction(1, 1 << (phase + 1)) > epsilon:
            phase += 1
        start = Fraction(3 * (1 << (phase - 1)))
        bound = Fraction(1, 1 << (phase + 1))
        sample_times = tuple(
            3 * (1 << (sample_phase - 1))
            for sample_phase in (phase, phase + 1, phase + 4)
        )
    for time in sample_times:
        certificate = phase_gap_certificate(time)
        require(time >= start
                and Fraction(certificate["hidden_secondary_gap"]) <= bound,
                (epsilon, time, bound, "uniform late residual bound"))
    return {
        "epsilon": str(epsilon), "phase": phase, "start_time": str(start),
        "uniform_residual_upper_bound": str(bound),
        "hidden_gap_tends_to_zero": True,
        "augmented_gap_minus_one_tends_to_zero": True,
        "sample_check_count": len(sample_times),
        "bound_rule": "initial 3/4, otherwise 2^-(N+1) for all phases at least N",
        "infinite_set_enumerated": False,
    }


def model_gap_certificate(base: Fraction, gap: Fraction, time: Fraction) -> dict:
    base, gap, time = Fraction(base), Fraction(gap), Fraction(time)
    require(base >= 0 and gap > 0 and time >= 0, (base, gap, time))
    defect = previous.closed_pair_defect("B", time)
    value = base + gap * time + defect
    secondary_line = base + 1 + gap * time
    augmented_line = base + 2 + gap * time
    hidden_gap = secondary_line - value
    extra_gap = augmented_line - value
    require(hidden_gap == 1 - defect and extra_gap == 2 - defect,
            (base, gap, time, "model gap identities"))
    require(hidden_gap > 0 and extra_gap > 1,
            (base, gap, time, "strict finite-time gaps"))
    return {
        "base": str(base), "direction_gap": str(gap), "time": str(time),
        "global_value": str(value), "secondary_line": str(secondary_line),
        "augmented_secondary_line": str(augmented_line),
        "hidden_gap": str(hidden_gap), "augmented_gap": str(extra_gap),
        "eta": str(gap), "gamma": str(base + 1),
        "hidden_point_is_exactly_optimal_at_this_time": False,
        "augmented_point_in_secondary_optimal_set": False,
        "augmented_point_in_level_one": True,
    }


def strict_hierarchy_certificate(base: Fraction, gap: Fraction) -> dict:
    base, gap = Fraction(base), Fraction(gap)
    require(base >= 0 and gap > 0, (base, gap))
    vanishing = vanishing_bound_certificate(Fraction(1, 16))
    time = Fraction(vanishing["start_time"])
    residual = secondary_gap(time)
    require(residual <= Fraction(1, 16), (base, gap, time, residual))
    require(Fraction(model_gap_certificate(base, gap, time)["augmented_gap"])
            == residual + 1, (base, gap, time, "strict hierarchy gap"))
    return {
        "base": str(base), "direction_gap": str(gap),
        "certificate_time": str(time), "residual_at_most_one_sixteenth": str(residual),
        "exact_visible_set": ["R_B"],
        "secondary_optimal_set": ["R_A", "R_B"],
        "zero_approximate_visible_set": ["R_A", "R_B"],
        "level_one_additional_witness": "R_B_plus_b_B_0",
        "exact_visible_strictly_smaller_than_zero_level": True,
        "zero_level_strictly_smaller_than_level_one": True,
        "exact_nets_have_common_limit": True,
        "zero_level_approximate_nets_have_common_limit": False,
        "relative_gap_of_augmented_constant_sequence_tends_to_zero": True,
        "relative_gap_alone_does_not_force_secondary_optimality": True,
    }


def infinite_approximation_audit() -> dict:
    times = tuple(map(Fraction, (0, "1/2", 1, "3/2", 2, 3, 4, 7,
                                 8, 15, 16, "31/2", 63)))
    phase_certificates = [phase_gap_certificate(time) for time in times]
    gap_times = tuple(map(Fraction, (0, "1/2", 1, 3, 7, 24)))
    model_certificates = [
        model_gap_certificate(base, gap, time)
        for base, gap in MODEL_CONFIGURATIONS for time in gap_times
    ]
    vanishing = [vanishing_bound_certificate(epsilon)
                 for epsilon in map(Fraction, (1, "3/4", "1/2", "1/16",
                                               "1/256", "1/4096"))]
    hierarchies = [strict_hierarchy_certificate(base, gap)
                   for base, gap in MODEL_CONFIGURATIONS]
    return {
        "phase_gap_certificate_count": len(phase_certificates),
        "initial_phase_certificate_count": sum(row["phase"] == 0
                                               for row in phase_certificates),
        "noninitial_residual_band_count": sum(row["phase"] >= 1
                                              for row in phase_certificates),
        "phase_gap_certificates": phase_certificates,
        "model_gap_certificate_count": len(model_certificates),
        "model_gap_certificates": model_certificates,
        "vanishing_bound_certificate_count": len(vanishing),
        "vanishing_sample_check_count": sum(row["sample_check_count"]
                                            for row in vanishing),
        "vanishing_bound_certificates": vanishing,
        "strict_hierarchy_certificate_count": len(hierarchies),
        "strict_hierarchy_certificates": hierarchies,
        "hidden_gap_limit": "0", "augmented_gap_limit": "1",
        "exact_visible_set": ["R_B"],
        "zero_approximate_visible_set": ["R_A", "R_B"],
        "strict_chain": "V < V_0 < V_1",
        "infinite_sets_enumerated": False,
        "finite_prefixes_replace_general_proof": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_approximation_audit()
    infinite = infinite_approximation_audit()
    return {
        "approximate_visible_hierarchy_law": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "extended_nonnegative_weights_allowed": True,
            "one_transversal_with_both_costs_finite_required": True,
            "finite_secondary_intercept_required": True,
            "arbitrary_nonnegative_real_level": True,
            "actual_gap_controlled_by_epsilon_with_limsup_at_most_L": True,
            "epsilon_convergence_to_L_not_required": True,
            "visible_level_equals_eta_level_with_base_at_most_gamma_plus_L": True,
            "visible_level_nonempty_compact": True,
            "every_point_realized_by_an_ordinary_constant_sequence": True,
            "individual_cluster_sets_nonempty_compact": True,
            "zero_level_equals_full_secondary_optimal_set": True,
            "zero_level_base_converges_to_gamma": True,
            "zero_level_direction_converges_to_eta": True,
            "zero_level_weighted_direction_residual_converges_to_zero": True,
            "common_limit_iff_cost_level_is_singleton": True,
            "exact_visible_set_contained_in_every_approximate_visible_level": True,
            "nets_allowed_for_nonmetrizable_product_spaces": True,
            "metrizability_required": False,
        },
        "relative_gap_boundary_law": {
            "round060_two_arm_model_reused_without_modification": True,
            "exact_visible_set_strictly_smaller_than_zero_level": True,
            "zero_level_strictly_smaller_than_level_one": True,
            "hidden_secondary_minimizer_has_strictly_positive_vanishing_absolute_gap": True,
            "augmented_transversal_has_absolute_gap_limit_one": True,
            "augmented_transversal_has_relative_gap_limit_zero": True,
            "augmented_transversal_is_not_secondary_optimal": True,
            "relative_gap_alone_does_not_force_secondary_optimality": True,
            "mechanism": "division by t erases bounded nonzero base-cost excess",
            "complete_relative_error_cluster_classification_claimed": False,
        },
        "finite_approximation_audit": finite,
        "infinite_approximation_audit": infinite,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
            "complete_relative_error_cluster_classification": False,
            "complete_inverse_characterization_for_arbitrary_existing_models": False,
            "infinite_secondary_intercept_cluster_law_classified": False,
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
        "schema": "typeb.branch01.approximate-visible-hierarchy.witness.v1",
        "round": 61, "claim_ids": ["B01-T163", "B01-T164"],
        "claims": [
            "Under the round057 hypotheses with finite secondary intercept, for every real L>=0 consider late nets with actual optimality gap d_alpha<=epsilon_alpha and limsup epsilon_alpha<=L. Their cluster-set union V_L is exactly M_*(L)={R:v(R)=eta,w(R)<=gamma+L}, a nonempty compact set. Every point is realized by an ordinary constant sequence with epsilon equal to its actual gap. Individual cluster sets are nonempty compact subsets of M_*(L). At L=0, V_0=M_*, base costs tend to gamma, direction costs tend to eta and weighted direction residuals tend to zero. All such nets have a common limit iff M_*(L) is a singleton. Exact optimal nets are included at every level, but their smaller visible set need not equal V_0.",
            "In the round060 two-arm model with m=2 and J={B}, for arbitrary a>=0,c>0, V={R_B}, while V_0=M_*={R_A,R_B}. The hidden R_A has constant-sequence gap 1-E_B(q)>0 tending to zero. Adding one zero-direction unit-base leaf to R_B gives a transversal with direction eta, base gamma+1, gap 2-E_B(q) tending to one and relative gap tending to zero, but it is not secondary optimal. Hence V is strictly smaller than V_0, which is strictly smaller than V_1; relative gap tending to zero alone does not force secondary-optimal cluster points. Exact nets have a common limit while zero-level approximate nets do not.",
        ],
        "main_module": "src/typeb/transport/branch01_approximate_visible_hierarchy.py",
        "independent_verifier": "测试/只读分支01第061轮近似可见层级验证.py",
        "theorem": "文档/分支01/定理/横超射线值的近似最优可见层级.md",
        "previous_round_witness": "见证/运输/branch01-secondary-visible-cluster.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived finite late-gap identities, cost levels, B-arm phases, residual bands, vanishing bounds and strict-hierarchy certificates are constructed. Finite hypergraphs and cost assignments are separately named exhaustive audits. Infinite sets are not enumerated. No saved target, solver, witness fitting or coefficient search is used; arbitrary ground sets and extended real weights remain covered by the general proof.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.approximate-visible-hierarchy.witness.v1",
            "schema")
    require(payload["round"] == 61
            and payload["claim_ids"] == ["B01-T163", "B01-T164"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 61, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "system_count": payload["result"]["finite_approximation_audit"]["system_count"],
        "transversal_total": payload["result"]["finite_approximation_audit"][
            "transversal_total"],
        "constant_sequence_level_check_count": payload["result"][
            "finite_approximation_audit"]["constant_sequence_level_check_count"],
        "phase_gap_certificate_count": payload["result"]["infinite_approximation_audit"][
            "phase_gap_certificate_count"],
        "model_gap_certificate_count": payload["result"]["infinite_approximation_audit"][
            "model_gap_certificate_count"],
        "strict_hierarchy_certificate_count": payload["result"][
            "infinite_approximation_audit"]["strict_hierarchy_certificate_count"],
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
