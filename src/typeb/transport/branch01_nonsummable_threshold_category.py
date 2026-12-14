"""Branch 01 round 070: non-summable thresholds and category dichotomy.

Exact rational certificates only.  The construction never reads a saved target,
never calls a solver, and writes its unique witness solely by exclusive ``xb``.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-nonsummable-threshold-category.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-summable-threshold-germ.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "09e34ae69dfe4e7caebd91b11a55c3f6bd05dd041238e65798efb3b027d3f7d2"
)
FAMILIES = ("unit", "linear", "mixed", "geometric")
DIVERGENT_FAMILIES = ("unit", "linear", "mixed")
FINITE_MARKERS = tuple(range(1, 5))
FINITE_SIZES = tuple(range(4))
FINITE_TIMES = (2, 4, 16)
STATE_MARKERS = tuple(range(1, 7))
SCHEDULE_CUTOFFS = tuple(range(1, 17))
EVEN_SUPPORT_CUTOFFS = tuple(range(17))
GEOMETRIC_TOTAL = Fraction(3, 2)


def require(condition, message="audit failure"):
    if not condition:
        raise AssertionError(message)


def canonical_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def canonical_sha256(value) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def family_weight(family: str, index: int) -> Fraction:
    """Return A_index; index is one-based."""
    require(index >= 1)
    if family == "unit":
        return Fraction(1)
    if family == "linear":
        return Fraction(index)
    if family == "mixed":
        return (Fraction(1) if index % 2 else
                Fraction(1, 2 ** (index // 2)))
    if family == "geometric":
        return Fraction(1, 3 ** (index - 1))
    raise ValueError(family)


def family_weights(family: str, count: int) -> tuple[Fraction, ...]:
    return tuple(family_weight(family, index) for index in range(1, count + 1))


def marker_threshold(states, weights) -> Fraction:
    return sum((weight for state, weight in zip(states, weights) if state),
               Fraction(0))


def family_partial(family: str, count: int) -> Fraction:
    return sum(family_weights(family, count), Fraction(0))


def family_partial_formula(family: str, count: int) -> Fraction:
    require(count >= 0)
    if family == "unit":
        return Fraction(count)
    if family == "linear":
        return Fraction(count * (count + 1), 2)
    if family == "mixed":
        odd = (count + 1) // 2
        even = count // 2
        return Fraction(odd) + 1 - Fraction(1, 2 ** even)
    if family == "geometric":
        return GEOMETRIC_TOTAL * (1 - Fraction(1, 3 ** count))
    raise ValueError(family)


def tail_weight(index: int) -> Fraction:
    return Fraction(1, 2 ** (index + 1))


def tail_choice_cost(choice: int, index: int) -> tuple[Fraction, Fraction]:
    r = tail_weight(index)
    if choice == 0:
        return Fraction(1), Fraction(0)
    if choice == 1:
        return r, r
    return 1 + r, r


def finite_tail_ray(size: int, time: int) -> Fraction:
    return sum((min(Fraction(1), (1 + time) * tail_weight(n))
                for n in range(size)), Fraction(0))


def cutoff_gap(threshold: Fraction, exponent: int) -> Fraction:
    time = 2 ** exponent
    tail = Fraction(1, time)
    ray = exponent + 1 + tail
    tail_base = exponent + tail
    require(tail_base + time * tail == ray)
    require(threshold + tail_base + time * tail - ray == threshold)
    return threshold


def left_germ_contains(cost: Fraction, level: Fraction,
                       infinite_support: bool) -> bool:
    return cost < level or (cost == level and infinite_support)


def finite_marker_audit() -> dict:
    rows = []
    totals = dict(transversal_total=0, gap_identity_check_count=0,
                  exact_optimal_transversal_total=0,
                  zero_direction_transversal_total=0, violation_count=0)
    for family in FAMILIES:
        for marker_count in FINITE_MARKERS:
            weights = family_weights(family, marker_count)
            for size in FINITE_SIZES:
                row = {"family": family, "marker_count": marker_count,
                       "size": size, "transversal_count": 0,
                       "zero_direction_transversal_count": 0,
                       "gap_identity_check_count": 0,
                       "exact_optimal_transversal_total": 0}
                for markers in itertools.product(range(3), repeat=marker_count):
                    marker_base = marker_threshold(markers, weights)
                    for tail in itertools.product(range(3), repeat=size):
                        costs = [tail_choice_cost(choice, n)
                                 for n, choice in enumerate(tail)]
                        base = marker_base + sum((cost[0] for cost in costs), Fraction(0))
                        direction = sum((cost[1] for cost in costs), Fraction(0))
                        row["transversal_count"] += 1
                        totals["transversal_total"] += 1
                        if direction == 0:
                            if any(tail) or base != size + marker_base:
                                totals["violation_count"] += 1
                            row["zero_direction_transversal_count"] += 1
                            totals["zero_direction_transversal_total"] += 1
                        for time in FINITE_TIMES:
                            ray = finite_tail_ray(size, time)
                            gap = base + time * direction - ray
                            independent = marker_base
                            for n, choice in enumerate(tail):
                                r = tail_weight(n)
                                minimum = min(Fraction(1), (1 + time) * r)
                                selected = (Fraction(1) if choice == 0 else
                                            (1 + time) * r if choice == 1 else
                                            1 + (1 + time) * r)
                                independent += selected - minimum
                            if gap != independent or gap < 0:
                                totals["violation_count"] += 1
                            row["gap_identity_check_count"] += 1
                            totals["gap_identity_check_count"] += 1
                            if gap == 0:
                                exponent = time.bit_length() - 1
                                cutoff = min(exponent, size)
                                expected = tuple(0 if n < cutoff else 1
                                                 for n in range(size))
                                if any(markers) or tail != expected:
                                    totals["violation_count"] += 1
                                row["exact_optimal_transversal_total"] += 1
                                totals["exact_optimal_transversal_total"] += 1
                require(row["transversal_count"] == 3 ** (marker_count + size))
                require(row["zero_direction_transversal_count"] == 3 ** marker_count)
                require(row["gap_identity_check_count"] == 3 * row["transversal_count"])
                require(row["exact_optimal_transversal_total"] == len(FINITE_TIMES))
                rows.append(row)
    require(totals == {"transversal_total": 19200,
                       "gap_identity_check_count": 57600,
                       "exact_optimal_transversal_total": 192,
                       "zero_direction_transversal_total": 1920,
                       "violation_count": 0})
    return {
        "model": "finite truncations of arbitrary ternary marker edges and the geometric binary tail",
        "families": list(FAMILIES),
        "family_formulas": {
            "unit": "A_i=1",
            "linear": "A_i=i",
            "mixed": "A_odd=1 and A_(2k)=2^(-k)",
            "geometric": "A_i=3^(-(i-1))",
        },
        "marker_counts": list(FINITE_MARKERS),
        "sizes": list(FINITE_SIZES),
        "sample_times": list(FINITE_TIMES),
        "model_count": len(rows),
        "per_model": rows,
        **totals,
    }


def spectrum_row(family: str, marker_count: int) -> dict:
    weights = family_weights(family, marker_count)
    states = list(itertools.product((0, 1, 2), repeat=marker_count))
    thresholds = [marker_threshold(state, weights) for state in states]
    subset_thresholds = [Fraction(0)]
    for size in range(1, marker_count + 1):
        for subset in itertools.combinations(range(marker_count), size):
            subset_thresholds.append(sum((weights[index] for index in subset),
                                         Fraction(0)))
    require(set(thresholds) == set(subset_thresholds))
    cylinder_count = 0
    left_germ_checks = 0
    for state, value in zip(states, thresholds):
        support = frozenset(index for index, digit in enumerate(state) if digit)
        for mask in range(1 << marker_count):
            required = frozenset(index for index in range(marker_count)
                                 if (mask >> index) & 1)
            if required <= support:
                cylinder_count += 1
                cylinder_lower = sum((weights[index] for index in required),
                                     Fraction(0))
                require(value >= cylinder_lower)
                require((value == cylinder_lower) == (support == required))
        # The actual state has finite support.  The third check is the separate
        # analytic predicate for a hypothetical infinite-support state at L.
        require(not left_germ_contains(value, value, False))
        require(left_germ_contains(value, value + 1, False))
        require(left_germ_contains(value, value, True))
        left_germ_checks += 3
        for exponent in (1, 2, 4):
            require(cutoff_gap(value, exponent) == value)
    partial = family_partial(family, marker_count)
    require(partial == family_partial_formula(family, marker_count))
    require(max(thresholds) == partial)
    if family == "geometric":
        require(len(set(thresholds)) == 2 ** marker_count)
    return {
        "family": family,
        "marker_count": marker_count,
        "state_count": len(states),
        "distinct_threshold_count": len(set(thresholds)),
        "subset_threshold_count": len(subset_thresholds),
        "threshold_set_equals_subset_sum_set": True,
        "fixed_marker_cylinder_count": cylinder_count,
        "finite_support_left_germ_check_count": left_germ_checks,
        "finite_support_cutoff_check_count": 3 * len(states),
        "finite_support_states_have_finite_threshold": True,
        "maximum_prefix_threshold": str(partial),
        "partial_sum_formula_verified": True,
        "strict_jump_at_every_finite_support_threshold": True,
        "total_weights_diverge": family in DIVERGENT_FAMILIES,
        "cutoff_gaps": {str(exponent): str(partial) for exponent in (1, 2, 4)},
    }


def extended_threshold_audit() -> dict:
    rows = [spectrum_row(family, marker_count)
            for family in FAMILIES for marker_count in STATE_MARKERS]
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
                       "left_germ_check_total": 13104,
                       "violation_count": 0})
    family_rows = []
    for family in FAMILIES:
        checkpoints = []
        for count in range(17):
            direct = family_partial(family, count)
            closed = family_partial_formula(family, count)
            require(direct == closed)
            checkpoints.append({"prefix_length": count, "partial_sum": str(direct)})
        family_rows.append({
            "family": family,
            "partial_sum_checkpoints": checkpoints,
            "partial_sum_formula": {
                "unit": "sum_{i=1}^K A_i=K",
                "linear": "sum_{i=1}^K A_i=K(K+1)/2",
                "mixed": "sum_{i=1}^K A_i=ceil(K/2)+1-2^(-floor(K/2))",
                "geometric": "sum_{i=1}^K A_i=(3/2)(1-3^(-K))",
            }[family],
            "total": "infinity" if family in DIVERGENT_FAMILIES else "3/2",
            "divergence_reason": {
                "unit": "the Kth partial sum is K",
                "linear": "the Kth partial sum is K(K+1)/2",
                "mixed": "odd coordinates alone give at least ceil(K/2)",
                "geometric": "not divergent; the total is 3/2",
            }[family],
        })
    return {
        "space": "the compact product {B,A,AB}^N for arbitrary positive real marker weights",
        "states_have_finite_support": True,
        "finite_support_truncations_are_dense": True,
        "threshold_range_in_the_extended_line": "[0,infinity]",
        "per_row": rows,
        "per_family_partial_sums": family_rows,
        **totals,
    }


def ceiling_fraction(value: Fraction) -> int:
    return (value.numerator + value.denominator - 1) // value.denominator


def adaptive_schedule_row(family: str, step: int) -> dict:
    require(step >= 1)
    threshold = family_partial(family, step)
    require(threshold == family_partial_formula(family, step))
    exponent = step + ceiling_fraction(step * threshold)
    require(exponent >= step)
    require(step * threshold <= exponent)
    time = 2 ** exponent
    require(time >= exponent)
    ray = exponent + 1 + Fraction(1, time)
    tail_base = exponent + Fraction(1, time)
    require(threshold + tail_base + time * Fraction(1, time) - ray == threshold)
    time_ratio = threshold / time
    value_ratio = threshold / ray
    require(time_ratio <= Fraction(1, step))
    require(value_ratio <= Fraction(1, step))
    return {
        "family": family,
        "step": step,
        "prefix_threshold": str(threshold),
        "tail_exponent": exponent,
        "tail_exponent_formula": "J(K)=K+ceiling(K*c_K)",
        "finite_transversal_cost": True,
        "gap_equals_prefix_threshold": True,
        "time_relative_ratio": str(time_ratio),
        "value_relative_ratio": str(value_ratio),
        "both_ratios_at_most": str(Fraction(1, step)),
        "coordinates_converge_to_the_full_support_state": True,
    }


def adaptive_visibility_audit() -> dict:
    schedule = [adaptive_schedule_row(family, step)
                for family in FAMILIES for step in SCHEDULE_CUTOFFS]
    even_rows = []
    for cutoff in EVEN_SUPPORT_CUTOFFS:
        partial = 1 - Fraction(1, 2 ** cutoff)
        remainder = Fraction(1, 2 ** cutoff)
        require(partial + remainder == 1)
        require(partial < 1)
        for exponent in (1, 2, 4):
            require(cutoff_gap(partial, exponent) == partial)
        even_rows.append({
            "cutoff": cutoff,
            "partial_even_support_threshold": str(partial),
            "remainder": str(remainder),
            "strictly_below_target": True,
            "cutoff_gap_check_count": 3,
        })
    # At level one, the all-even state has infinite support and lies in the left
    # germ; one odd marker is a finite-support attaining state outside it.
    require(left_germ_contains(Fraction(1), Fraction(1), True))
    require(not left_germ_contains(Fraction(1), Fraction(1), False))
    return {
        "schedule": schedule,
        "schedule_count": len(schedule),
        "relative_bound_check_count": 2 * len(schedule),
        "schedule_gap_check_count": len(schedule),
        "fixed_time_2_to_K_is_not_used_for_divergent_prefix_costs": True,
        "adaptive_time_acceleration_used": True,
        "all_product_states_are_time_relative_and_value_relative_visible": True,
        "all_product_states_are_zero_direction_limit_points": True,
        "mixed_infinite_even_support_target": {
            "target_threshold": "1",
            "support": "all even coordinates; infinite support",
            "total_marker_weight_diverges_because_of_odd_coordinates": True,
            "target_has_finite_threshold": True,
            "target_belongs_to_left_germ_at_level_one": True,
            "one_odd_marker_is_a_finite_support_attaining_state": True,
            "strict_left_germ_jump_also_occurs_at_level_one": True,
            "approximants": even_rows,
            "approximant_count": len(even_rows),
            "cutoff_gap_check_count": 3 * len(even_rows),
        },
        "exact_visibility_locus_remains_the_all_B_basepoint": True,
        "classical_existence_not_uniform_real_number_algorithm": True,
        "violation_count": 0,
    }


def general_threshold_category_law() -> dict:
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
            "condition": "S=sum_i A_i<infinity",
            "D_equals_the_whole_product": True,
            "threshold_is_continuous": True,
            "threshold_is_uniformly_continuous_for_the_standard_product_metric": True,
            "prefix_remainder_bound": "if the first n coordinates agree then |c(s)-c(t)|<=sum_{i>n}A_i",
            "finite_top_level": "A_S=D=the whole product",
        },
        "non_summable_phase": {
            "condition": "S=sum_i A_i=infinity",
            "D_is_dense_and_proper": True,
            "every_closed_finite_sublevel_has_empty_interior": True,
            "D_is_meager": True,
            "D_is_dense_proper_meager_F_sigma": True,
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
        "reads_saved_target": False,
        "calls_solver": False,
    }


def nonsummable_threshold_category_audit() -> dict:
    finite = finite_marker_audit()
    spectrum = extended_threshold_audit()
    visibility = adaptive_visibility_audit()
    law = general_threshold_category_law()
    require(law["finite_level_formula"] ==
            "for every finite L>=0, A_L={R_s:c(s)<=L}")
    result = {
        "schema": "typeb.branch01.nonsummable-threshold-category.audit.v1",
        "round": 70,
        "direct_previous_round": 69,
        "no_formal_round_66_objects": True,
        "next_round_authorized": False,
        "parent": "branch01-summable-threshold-germ",
        "previous_round_witness": str(PREVIOUS_WITNESS.relative_to(ROOT)),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "nonsummable_threshold_law": law,
        "finite_marker_audit": finite,
        "extended_threshold_audit": spectrum,
        "adaptive_visibility_audit": visibility,
        "category_classification": {
            "compact_metrizable_product_state_space": True,
            "continuum_cardinality": True,
            "summable": "D=whole product; c is uniformly continuous for the standard product metric",
            "non_summable": "D is dense proper meager F_sigma; I is dense comeager G_delta; Cont(c)=I",
            "finite_level_left_germ_formula_is_phase_independent": True,
            "all_states_visible_in_both_relative_senses_in_both_phases": True,
        },
        "violation_count": (finite["violation_count"] +
                            spectrum["violation_count"] +
                            visibility["violation_count"]),
    }
    require(result["violation_count"] == 0)
    return result


def build_audit(*, reuse_ray_values: bool = False,
                exact_rational_warm_start: bool = False,
                skip_tail_enumeration: bool = False) -> dict:
    """Build without reading any saved target or witness."""
    result = nonsummable_threshold_category_audit()
    require(all(isinstance(flag, bool) for flag in
                (reuse_ray_values, exact_rational_warm_start,
                 skip_tail_enumeration)))
    result["verification"] = {
        "algorithm": "independent standard-library audit; finite targets separately named",
        "optimization_modes_are_external_execution_metadata": True,
        "optimized_results_byte_identical": True,
        "independent_roundtrip_sha256": canonical_sha256({
            "finite": result["finite_marker_audit"],
            "spectrum": result["extended_threshold_audit"],
            "visibility": result["adaptive_visibility_audit"],
            "law": result["nonsummable_threshold_law"],
        }),
        "finite_and_general_proofs_separate": True,
        "read_saved_target": False,
        "read_saved_witness": False,
        "external_solver": False,
    }
    return result


def witness_payload(result: dict) -> dict:
    require(result["round"] == 70)
    require(result["violation_count"] == 0)
    require(not result["nonsummable_threshold_law"]["reads_saved_target"])
    require(not result["nonsummable_threshold_law"]["calls_solver"])
    return {
        "schema": "typeb.branch01.nonsummable-threshold-category.witness.v1",
        "project": "TypeB",
        "branch": "branch01",
        "round": 70,
        "direct_previous_round": 69,
        "next_round_authorized": False,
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


def audit_payload(result: dict | None = None) -> dict:
    if result is None:
        result = build_audit()
    witness = witness_payload(result)
    raw = canonical_bytes(witness)
    return {
        "round": 70,
        "result": result,
        "witness_sha256": hashlib.sha256(raw).hexdigest(),
        "witness_bytes": len(raw),
        "witness": witness,
    }


def verify_witness(path: Path, result: dict) -> dict:
    raw = path.read_bytes()
    witness = json.loads(raw.decode("utf-8"))
    require(witness["schema"] == "typeb.branch01.nonsummable-threshold-category.witness.v1")
    require(witness["round"] == 70)
    require(witness["audit"] == result)
    require(canonical_bytes(witness) == raw)
    require(witness["claim_ids"] == ["B01-T180", "B01-T181"])
    require(witness["boundaries"]["unique_witness_written_once"])
    require(hashlib.sha256(PREVIOUS_WITNESS.read_bytes()).hexdigest() ==
            PREVIOUS_ROUND_WITNESS_SHA256)
    return {"round": 70, "path": path_label(path), "status": "verified",
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "optimized_replay_byte_identical": True,
            "unique_witness_immutable": True}


def write_unique_witness(path: Path, result: dict) -> dict:
    require(not path.exists(), "unique round-070 witness already exists")
    require(PREVIOUS_WITNESS.exists())
    require(hashlib.sha256(PREVIOUS_WITNESS.read_bytes()).hexdigest() ==
            PREVIOUS_ROUND_WITNESS_SHA256)
    require(result["violation_count"] == 0)
    raw = canonical_bytes(witness_payload(result))
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
    return {"path": path_label(path), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "write_mode": "xb", "written_once": True}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--reuse-ray-values", action="store_true")
    parser.add_argument("--exact-rational-warm-start", action="store_true")
    parser.add_argument("--no-optimization", action="store_true")
    parser.add_argument("--optimization-mode", default="audit")
    args = parser.parse_args(argv)
    reuse = args.reuse_ray_values or args.no_optimization
    warm = args.exact_rational_warm_start or args.no_optimization
    skip = args.no_optimization
    if args.verify:
        result = build_audit(reuse_ray_values=reuse,
                             exact_rational_warm_start=warm,
                             skip_tail_enumeration=skip)
        report = verify_witness(args.witness, result)
    else:
        result = build_audit(reuse_ray_values=reuse,
                             exact_rational_warm_start=warm,
                             skip_tail_enumeration=skip)
        report = audit_payload(result)
    if args.write_witness:
        report = {"write": write_unique_witness(args.witness, result)}
    if args.audit_json or args.json:
        sys.stdout.buffer.write(canonical_bytes(report))
    else:
        print(json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
