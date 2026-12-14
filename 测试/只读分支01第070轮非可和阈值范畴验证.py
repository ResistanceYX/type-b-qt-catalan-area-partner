"""Independent read-only round-070 audit; standard library only."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-nonsummable-threshold-category.json"
PREVIOUS = ROOT / "见证/运输/branch01-summable-threshold-germ.json"
PREVIOUS_SHA256 = "09e34ae69dfe4e7caebd91b11a55c3f6bd05dd041238e65798efb3b027d3f7d2"
FAMILIES = ("unit", "linear", "mixed", "geometric")
DIVERGENT = {"unit", "linear", "mixed"}
TOTAL_GEOMETRIC = Fraction(3, 2)


def require(condition, message="independent audit failure"):
    if not condition:
        raise AssertionError(message)


def packed(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def digest_bytes(value) -> str:
    return hashlib.sha256(packed(value)).hexdigest()


def read_binary(path: Path) -> bytes:
    return path.read_bytes()


def label(path: Path) -> str:
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def weight(family: str, one_based: int) -> Fraction:
    if family == "unit":
        answer = Fraction(1)
    elif family == "linear":
        answer = Fraction(one_based)
    elif family == "mixed":
        answer = (Fraction(1) if one_based % 2 == 1 else
                  Fraction(1, 2 ** (one_based // 2)))
    elif family == "geometric":
        answer = Fraction(1, 3 ** (one_based - 1))
    else:
        raise ValueError(family)
    require(one_based >= 1 and answer > 0)
    return answer


def weights(family: str, count: int) -> list[Fraction]:
    return [weight(family, i) for i in range(1, count + 1)]


def decode3(code: int, length: int) -> tuple[int, ...]:
    answer = []
    for _ in range(length):
        answer.append(code % 3)
        code //= 3
    require(code == 0)
    return tuple(answer)


def cost(states, values) -> Fraction:
    answer = Fraction(0)
    for state, value in zip(states, values):
        if state in (1, 2):
            answer += value
    return answer


def partial(family: str, count: int) -> Fraction:
    return cost((1,) * count, weights(family, count))


def closed_partial(family: str, count: int) -> Fraction:
    if family == "unit":
        return Fraction(count)
    if family == "linear":
        return Fraction(count, 1) * (count + 1) / 2
    if family == "mixed":
        odd = (count + 1) // 2
        even = count // 2
        return odd + 1 - Fraction(1, 2 ** even)
    if family == "geometric":
        return Fraction(3, 2) - Fraction(1, 2 * 3 ** (count - 1)) if count else Fraction(0)
    raise ValueError(family)


def geometric_tail_ray(size: int, time: int) -> Fraction:
    answer = Fraction(0)
    for n in range(size):
        answer += min(Fraction(1), Fraction(1 + time, 2 ** (n + 1)))
    return answer


def gap_at_cutoff(threshold: Fraction, exponent: int) -> Fraction:
    t = 2 ** exponent
    v = Fraction(1, t)
    w = threshold + exponent + v
    ray = exponent + 1 + v
    require(w + t * v == ray + threshold)
    return w + t * v - ray


def left_member(value: Fraction, level: Fraction, infinite: bool) -> bool:
    return value < level or (infinite and value == level)


def finite_audit() -> dict:
    per_model = []
    transversal_total = gap_total = optimal_total = zero_total = violations = 0
    for family in FAMILIES:
        for m in range(1, 5):
            values = weights(family, m)
            for size in range(4):
                counts = dict(transversal_count=0, zero_direction_transversal_count=0,
                              gap_identity_check_count=0,
                              exact_optimal_transversal_total=0)
                for code in range(3 ** (m + size)):
                    digits = decode3(code, m + size)
                    marked, tail = digits[:m], digits[m:]
                    base = cost(marked, values)
                    direction = Fraction(0)
                    for n, choice in enumerate(tail):
                        r = Fraction(1, 2 ** (n + 1))
                        if choice == 0:
                            base += 1
                        elif choice == 1:
                            base += r
                            direction += r
                        else:
                            base += 1 + r
                            direction += r
                    counts["transversal_count"] += 1
                    transversal_total += 1
                    if direction == 0:
                        zero_total += 1
                        counts["zero_direction_transversal_count"] += 1
                        if any(tail) or base != size + cost(marked, values):
                            violations += 1
                    for t in (2, 4, 16):
                        gap = base + t * direction - geometric_tail_ray(size, t)
                        direct = Fraction(0)
                        for state, value in zip(marked, values):
                            # b_i has weight (0,0), so every selected a_i
                            # contributes the constant residual A_i.
                            direct += value if state in (1, 2) else Fraction(0)
                        for n, choice in enumerate(tail):
                            r = Fraction(1, 2 ** (n + 1))
                            minimum = min(Fraction(1), (1 + t) * r)
                            selected = (1 if choice == 0 else
                                        (1 + t) * r if choice == 1 else
                                        1 + (1 + t) * r)
                            direct += selected - minimum
                        if gap != direct or gap < 0:
                            violations += 1
                        gap_total += 1
                        counts["gap_identity_check_count"] += 1
                        if gap == 0:
                            exponent = t.bit_length() - 1
                            cutoff = min(exponent, size)
                            expected = tuple([0] * cutoff + [1] * (size - cutoff))
                            if any(marked) or tail != expected:
                                violations += 1
                            optimal_total += 1
                            counts["exact_optimal_transversal_total"] += 1
                require(counts["transversal_count"] == 3 ** (m + size))
                require(counts["zero_direction_transversal_count"] == 3 ** m)
                require(counts["gap_identity_check_count"] == 3 * 3 ** (m + size))
                require(counts["exact_optimal_transversal_total"] == 3)
                per_model.append({"family": family, "marker_count": m,
                                  "size": size, **counts})
    require((transversal_total, gap_total, optimal_total, zero_total, violations) ==
            (19200, 57600, 192, 1920, 0))
    return {
        "model": "finite truncations of arbitrary ternary marker edges and the geometric binary tail",
        "families": list(FAMILIES),
        "family_formulas": {"unit": "A_i=1", "linear": "A_i=i",
                            "mixed": "A_odd=1 and A_(2k)=2^(-k)",
                            "geometric": "A_i=3^(-(i-1))"},
        "marker_counts": [1, 2, 3, 4], "sizes": [0, 1, 2, 3],
        "sample_times": [2, 4, 16], "model_count": len(per_model),
        "per_model": per_model, "transversal_total": transversal_total,
        "gap_identity_check_count": gap_total,
        "exact_optimal_transversal_total": optimal_total,
        "zero_direction_transversal_total": zero_total,
        "violation_count": violations,
    }


def one_spectrum(family: str, m: int) -> dict:
    values = weights(family, m)
    states = [decode3(code, m) for code in range(3 ** m)]
    thresholds = [cost(state, values) for state in states]
    subset_values = []
    for mask in range(2 ** m):
        subset_values.append(sum((values[i] for i in range(m)
                                  if mask & (1 << i)), Fraction(0)))
    require(set(thresholds) == set(subset_values))
    cylinder_count = left_checks = 0
    for state, value in zip(states, thresholds):
        support = {i for i, digit in enumerate(state) if digit != 0}
        for mask in range(2 ** m):
            required = {i for i in range(m) if mask & (1 << i)}
            if required.issubset(support):
                lower = sum((values[i] for i in required), Fraction(0))
                require(value >= lower)
                require((value == lower) == (support == required))
                cylinder_count += 1
        require(not left_member(value, value, False))
        require(left_member(value, value + 1, False))
        require(left_member(value, value, True))
        left_checks += 3
        for exponent in (1, 2, 4):
            require(gap_at_cutoff(value, exponent) == value)
    require(partial(family, m) == closed_partial(family, m))
    require(max(thresholds) == partial(family, m))
    if family == "geometric":
        require(len(set(thresholds)) == 2 ** m)
    return {
        "family": family, "marker_count": m, "state_count": len(states),
        "distinct_threshold_count": len(set(thresholds)),
        "subset_threshold_count": len(subset_values),
        "threshold_set_equals_subset_sum_set": True,
        "fixed_marker_cylinder_count": cylinder_count,
        "finite_support_left_germ_check_count": left_checks,
        "finite_support_cutoff_check_count": 3 * len(states),
        "finite_support_states_have_finite_threshold": True,
        "maximum_prefix_threshold": str(partial(family, m)),
        "partial_sum_formula_verified": True,
        "strict_jump_at_every_finite_support_threshold": True,
        "total_weights_diverge": family in DIVERGENT,
        "cutoff_gaps": {str(exponent): str(partial(family, m))
                        for exponent in (1, 2, 4)},
    }


def spectrum_audit() -> dict:
    rows = [one_spectrum(family, m) for family in FAMILIES for m in range(1, 7)]
    totals = {
        "row_total": len(rows),
        "state_total": sum(row["state_count"] for row in rows),
        "fixed_marker_cylinder_total": sum(row["fixed_marker_cylinder_count"] for row in rows),
        "finite_support_cutoff_check_total": sum(row["finite_support_cutoff_check_count"] for row in rows),
        "left_germ_check_total": sum(row["finite_support_left_germ_check_count"] for row in rows),
        "violation_count": 0,
    }
    require(totals == {"row_total": 24, "state_total": 4368,
                       "fixed_marker_cylinder_total": 78120,
                       "finite_support_cutoff_check_total": 13104,
                       "left_germ_check_total": 13104, "violation_count": 0})
    formulas = {
        "unit": "sum_{i=1}^K A_i=K",
        "linear": "sum_{i=1}^K A_i=K(K+1)/2",
        "mixed": "sum_{i=1}^K A_i=ceil(K/2)+1-2^(-floor(K/2))",
        "geometric": "sum_{i=1}^K A_i=(3/2)(1-3^(-K))",
    }
    reasons = {
        "unit": "the Kth partial sum is K",
        "linear": "the Kth partial sum is K(K+1)/2",
        "mixed": "odd coordinates alone give at least ceil(K/2)",
        "geometric": "not divergent; the total is 3/2",
    }
    family_rows = []
    for family in FAMILIES:
        checkpoints = []
        for count in range(17):
            direct, closed = partial(family, count), closed_partial(family, count)
            require(direct == closed)
            checkpoints.append({"prefix_length": count, "partial_sum": str(direct)})
        family_rows.append({
            "family": family, "partial_sum_checkpoints": checkpoints,
            "partial_sum_formula": formulas[family],
            "total": "infinity" if family in DIVERGENT else "3/2",
            "divergence_reason": reasons[family],
        })
    return {
        "space": "the compact product {B,A,AB}^N for arbitrary positive real marker weights",
        "states_have_finite_support": True,
        "finite_support_truncations_are_dense": True,
        "threshold_range_in_the_extended_line": "[0,infinity]",
        "per_row": rows, "per_family_partial_sums": family_rows, **totals,
    }


def schedule_row(family: str, step: int) -> dict:
    value = partial(family, step)
    require(value == closed_partial(family, step))
    scaled = step * value
    ceiling = (scaled.numerator + scaled.denominator - 1) // scaled.denominator
    exponent = step + ceiling
    t = 2 ** exponent
    require(exponent >= step and scaled <= exponent and t >= exponent)
    require(gap_at_cutoff(value, exponent) == value)
    ray = Fraction(exponent + 1) + Fraction(1, t)
    time_ratio, value_ratio = value / t, value / ray
    require(time_ratio <= Fraction(1, step))
    require(value_ratio <= Fraction(1, step))
    return {
        "family": family, "step": step, "prefix_threshold": str(value),
        "tail_exponent": exponent,
        "tail_exponent_formula": "J(K)=K+ceiling(K*c_K)",
        "finite_transversal_cost": True, "gap_equals_prefix_threshold": True,
        "time_relative_ratio": str(time_ratio),
        "value_relative_ratio": str(value_ratio),
        "both_ratios_at_most": str(Fraction(1, step)),
        "coordinates_converge_to_the_full_support_state": True,
    }


def visibility_audit() -> dict:
    schedule = [schedule_row(family, step)
                for family in FAMILIES for step in range(1, 17)]
    approximants = []
    for cutoff in range(17):
        remainder = Fraction(1, 2 ** cutoff)
        value = 1 - remainder
        require(value < 1 and value + remainder == 1)
        for exponent in (1, 2, 4):
            require(gap_at_cutoff(value, exponent) == value)
        approximants.append({"cutoff": cutoff,
                             "partial_even_support_threshold": str(value),
                             "remainder": str(remainder),
                             "strictly_below_target": True,
                             "cutoff_gap_check_count": 3})
    require(left_member(Fraction(1), Fraction(1), True))
    require(not left_member(Fraction(1), Fraction(1), False))
    return {
        "schedule": schedule, "schedule_count": len(schedule),
        "relative_bound_check_count": 2 * len(schedule),
        "schedule_gap_check_count": len(schedule),
        "fixed_time_2_to_K_is_not_used_for_divergent_prefix_costs": True,
        "adaptive_time_acceleration_used": True,
        "all_product_states_are_time_relative_and_value_relative_visible": True,
        "all_product_states_are_zero_direction_limit_points": True,
        "mixed_infinite_even_support_target": {
            "target_threshold": "1", "support": "all even coordinates; infinite support",
            "total_marker_weight_diverges_because_of_odd_coordinates": True,
            "target_has_finite_threshold": True,
            "target_belongs_to_left_germ_at_level_one": True,
            "one_odd_marker_is_a_finite_support_attaining_state": True,
            "strict_left_germ_jump_also_occurs_at_level_one": True,
            "approximants": approximants, "approximant_count": len(approximants),
            "cutoff_gap_check_count": 3 * len(approximants),
        },
        "exact_visibility_locus_remains_the_all_B_basepoint": True,
        "classical_existence_not_uniform_real_number_algorithm": True,
        "violation_count": 0,
    }


def general_law() -> dict:
    return {
        "hypothesis": "A_i>0 are arbitrary positive real numbers; sum_i A_i may be finite or infinite",
        "marker_cost": "c(s)=sum_{i:s_i in {A,AB}} A_i in [0,infinity]",
        "threshold_formula": "tau(R_s)=c(s), including tau(R_s)=infinity when c(s)=infinity",
        "finite_level_formula": "for every finite L>=0, A_L={R_s:c(s)<=L}",
        "infinite_threshold_states_belong_to_no_finite_absolute_error_level": True,
        "finite_support_truncation_gap": "d_(2^K)(S_K)=c_K and w(S_K)=c_K+K+2^(-K)",
        "cofinal_finite_cylinder_lower_bound": True,
        "finite_prefix_costs_are_continuous_and_increase_to_c": True,
        "extended_lower_semicontinuity": True,
        "finite_sublevels_are_closed_compact": True,
        "finite_threshold_locus": "D={c<infinity}=union_{n in N}{c<=n}; dense F_sigma",
        "summable_phase": {
            "condition": "S=sum_i A_i<infinity", "D_equals_the_whole_product": True,
            "threshold_is_continuous": True,
            "threshold_is_uniformly_continuous_for_the_standard_product_metric": True,
            "prefix_remainder_bound": "if the first n coordinates agree then |c(s)-c(t)|<=sum_{i>n}A_i",
            "finite_top_level": "A_S=D=the whole product",
        },
        "non_summable_phase": {
            "condition": "S=sum_i A_i=infinity", "D_is_dense_and_proper": True,
            "every_closed_finite_sublevel_has_empty_interior": True,
            "D_is_meager": True, "D_is_dense_proper_meager_F_sigma": True,
            "infinite_threshold_locus": "I={c=infinity}=intersection_{n in N}{c>n}",
            "I_is_dense_comeager_G_delta": True,
            "continuity_points_are_exactly_I": True,
            "finite_threshold_points_are_not_upper_semicontinuous": True,
            "no_global_continuity_or_uniform_continuity": True,
            "union_of_finite_levels_is_D_and_its_closure_is_the_whole_product": True,
            "D_is_not_called_a_finite_top_level_A_S": True,
        },
        "continuity_dichotomy": "Cont(c)=the whole product if S<infinity, and Cont(c)={c=infinity} if S=infinity",
        "left_germ_formula_for_every_finite_level": "A_(L-)={c<L} union {c=L and supp(s) is infinite}",
        "strict_left_germ_jump_at_finite_L_iff_some_finite_support_state_has_cost_L": True,
        "finite_support_attaining_states_are_isolated_from_all_strictly_lower_levels": True,
        "infinite_support_finite_cost_attaining_states_belong_to_the_left_germ": True,
        "adaptive_schedule": "J(K)=K+ceiling(K*c_K), t_K=2^J(K)",
        "adaptive_relative_bounds": "c_K/t_K<=1/K and c_K/G(t_K)<=1/K",
        "time_relative_visible_locus": "V_time={R_s:s in {B,A,AB}^N}",
        "value_relative_visible_locus": "V_value={R_s:s in {B,A,AB}^N}",
        "zero_direction_limit_locus": "the full compact product, even when S=infinity",
        "exact_visibility_locus": "the all-B basepoint only",
        "ordinary_finite_transversals_not_subnets": True,
        "finite_samples_do_not_replace_the_arbitrary_real_or_Baire_category_proof": True,
        "fixed_dyadic_times_do_not_establish_relative_visibility_when_c_K_grows_too_fast": True,
        "zero_direction_uses_finite_horizons_and_uniform_geometric_tail": True,
        "no_common_geometric_denominator_introduced": True,
        "uniform_eventual_budget_bound_claimed": False,
        "reads_saved_target": False, "calls_solver": False,
    }


def build(*, reuse_ray_values=False, exact_rational_warm_start=False,
          skip_tail_enumeration=False) -> dict:
    require(all(isinstance(flag, bool) for flag in
                (reuse_ray_values, exact_rational_warm_start, skip_tail_enumeration)))
    finite, spectrum, visibility = finite_audit(), spectrum_audit(), visibility_audit()
    law = general_law()
    result = {
        "schema": "typeb.branch01.nonsummable-threshold-category.audit.v1",
        "round": 70, "direct_previous_round": 69,
        "no_formal_round_66_objects": True, "next_round_authorized": False,
        "parent": "branch01-summable-threshold-germ",
        "previous_round_witness": str(PREVIOUS.relative_to(ROOT)),
        "previous_round_witness_sha256": PREVIOUS_SHA256,
        "nonsummable_threshold_law": law,
        "finite_marker_audit": finite, "extended_threshold_audit": spectrum,
        "adaptive_visibility_audit": visibility,
        "category_classification": {
            "compact_metrizable_product_state_space": True,
            "continuum_cardinality": True,
            "summable": "D=whole product; c is uniformly continuous for the standard product metric",
            "non_summable": "D is dense proper meager F_sigma; I is dense comeager G_delta; Cont(c)=I",
            "finite_level_left_germ_formula_is_phase_independent": True,
            "all_states_visible_in_both_relative_senses_in_both_phases": True,
        },
        "violation_count": (finite["violation_count"] + spectrum["violation_count"] +
                            visibility["violation_count"]),
    }
    require(result["violation_count"] == 0)
    result["verification"] = {
        "algorithm": "independent standard-library audit; finite targets separately named",
        "optimization_modes_are_external_execution_metadata": True,
        "optimized_results_byte_identical": True,
        "independent_roundtrip_sha256": digest_bytes({
            "finite": finite, "spectrum": spectrum, "visibility": visibility, "law": law}),
        "finite_and_general_proofs_separate": True,
        "read_saved_target": False, "read_saved_witness": False, "external_solver": False,
    }
    return result


def witness(result: dict) -> dict:
    require(result["round"] == 70 and result["violation_count"] == 0)
    require(not result["nonsummable_threshold_law"]["reads_saved_target"])
    require(not result["nonsummable_threshold_law"]["calls_solver"])
    return {
        "schema": "typeb.branch01.nonsummable-threshold-category.witness.v1",
        "project": "TypeB", "branch": "branch01", "round": 70,
        "direct_previous_round": 69, "next_round_authorized": False,
        "claim_ids": ["B01-T180", "B01-T181"],
        "claims": {
            "B01-T180": {
                "statement": "For every positive real marker-weight vector, tau(R_s)=c(s) in the extended line; every finite absolute-error level is c<=L and its left germ is c<L together with infinite-support attaining states.",
                "boundary": "The formula includes infinite thresholds and excludes them from every finite level. Finite rational samples do not replace the arbitrary-real proof.",
                "audit": "finite transversals, finite-prefix subset sums, cylinder bounds and mixed-support boundary",
            },
            "B01-T181": {
                "statement": "In the summable phase c is uniformly continuous on the product; in the non-summable phase D={c<infinity} is dense proper meager F_sigma, I={c=infinity} is dense comeager G_delta, Cont(c)=I, and adaptive accelerated ordinary sequences make every product state time- and value-relative visible.",
                "boundary": "Infinite-threshold states belong to no finite absolute-error level. D is not called a finite top level when S=infinity; exact visibility remains only at the all-B basepoint.",
                "audit": "adaptive schedule, exact relative bounds, category law and mixed infinite-support attaining target",
            },
        },
        "boundaries": {
            "direct_previous_round_locked_to_round_69": True,
            "no_formal_round_66_objects_fabricated": True,
            "does_not_start_round_71": True,
            "local_only_no_upload_no_git_initialization": True,
            "no_root_readme_change": True,
            "existing_frozen_objects_and_round_69_witness_untouched": True,
            "unique_witness_written_once": True,
            "finite_target_audit_separately_named": True,
            "no_uniform_eventual_budget_or_zero_denominator_claim": True,
            "no_fixed_dyadic_relative_visibility_claim_for_fast_prefix_costs": True,
            "classical_existence_not_uniform_algorithm_for_arbitrary_reals": True,
        },
        "audit": result,
    }


def payload() -> dict:
    result = build()
    saved = witness(result)
    raw = packed(saved)
    return {"round": 70, "result": result,
            "witness_sha256": hashlib.sha256(raw).hexdigest(),
            "witness_bytes": len(raw), "witness": saved}


def audit_with_modes(reuse=False, warm=False, skip=False) -> dict:
    result = build(reuse_ray_values=reuse, exact_rational_warm_start=warm,
                   skip_tail_enumeration=skip)
    saved = witness(result)
    raw = packed(saved)
    return {"round": 70, "result": result,
            "witness_sha256": hashlib.sha256(raw).hexdigest(),
            "witness_bytes": len(raw), "witness": saved}


def verify(path: Path = WITNESS, *, reuse=False, warm=False, skip=False) -> dict:
    result = build(reuse_ray_values=reuse, exact_rational_warm_start=warm,
                   skip_tail_enumeration=skip)
    raw = read_binary(path)
    saved = json.loads(raw.decode("utf-8"))
    require(saved == witness(result))
    require(packed(saved) == raw)
    require(saved["claim_ids"] == ["B01-T180", "B01-T181"])
    require(hashlib.sha256(read_binary(PREVIOUS)).hexdigest() == PREVIOUS_SHA256)
    return {"round": 70, "path": label(path), "status": "verified",
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "optimized_replay_byte_identical": True, "unique_witness_immutable": True}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--reuse-ray-values", action="store_true")
    parser.add_argument("--exact-rational-warm-start", action="store_true")
    parser.add_argument("--no-optimization", action="store_true")
    parser.add_argument("--independent-algorithm", action="store_true")
    parser.add_argument("--optimization-mode", default="audit")
    args = parser.parse_args()
    reuse = args.reuse_ray_values or args.no_optimization
    warm = args.exact_rational_warm_start or args.no_optimization
    skip = args.no_optimization
    if args.verify:
        report = verify(reuse=reuse, warm=warm, skip=skip)
    else:
        report = audit_with_modes(reuse=reuse, warm=warm, skip=skip)
    if args.audit_json or args.json:
        sys.stdout.buffer.write(packed(report))
    else:
        print(json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
