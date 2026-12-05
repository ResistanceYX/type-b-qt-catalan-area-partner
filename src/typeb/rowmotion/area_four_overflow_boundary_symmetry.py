#!/usr/bin/env python3
"""Round 147: overflow-contained horizontal symmetry and boundary leakage.

Within the round-146 Ti-age-invariant class, a Tj square is internal,
last-overflow, stable-to-overflow, or wholly stable.  Its horizontal age change
is respectively alpha(a)-alpha(a+1), alpha(a)-omega(a+1), omega(a), or zero.
Internal and last-overflow invariance give a four-integer family with constant
alpha and omega(a)=alpha for a>=3.  This kills every boundary spike but retains
late NE jump alpha; cross invariance additionally forces alpha=0.  Explicit
positive rules separate all four symmetry levels.  No target data are read.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections.abc import Callable
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向边界对称.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
KINDS = ("interior", "last", "cross", "stable")
MOTIONS = hnc.MOTIONS
State = tuple[int, int, int]
AgeFunction = Callable[[int], int]
LayerRule = Callable[[int, int, int], int]
Early = tuple[int, int, int]


class VerificationError(ValueError):
    """A square classification, family formula, path, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_early(early: Early) -> None:
    require(isinstance(early, tuple) and len(early) == 3 and
            all(type(value) is int for value in early), early)


def validate_alpha(alpha: int) -> None:
    require(type(alpha) is int, alpha)


def tj_square_kind(i: int, j: int, age: int) -> str:
    hai.validate_state(i, j, age)
    require(j >= i + 2, (i, j, age))
    if age < i:
        return "interior"
    if age == i:
        return "last"
    if age == i + 1:
        return "cross"
    return "stable"


def tj_age_change_formula(i: int, j: int, age: int,
                          omega: AgeFunction, alpha: AgeFunction) -> int:
    kind = tj_square_kind(i, j, age)
    if kind == "interior":
        return alpha(age) - alpha(age + 1)
    if kind == "last":
        return alpha(age) - omega(age + 1)
    if kind == "cross":
        return omega(age)
    return 0


def observed_tj_age_change(rule: LayerRule, state: State) -> int:
    i, j, age = state
    tj_square_kind(i, j, age)
    return hai.horizontal_age_change(rule, "T_j", state)


def family_layer(i: int, j: int, age: int, early: Early, alpha: int) -> int:
    """Overflow-contained symmetric family; late omega(a) equals alpha."""
    hai.validate_state(i, j, age)
    validate_early(early)
    validate_alpha(alpha)
    if age > i:
        return i + j
    if age < 3:
        correction = early[age] + alpha * (i - hai.anchor(age))
    else:
        correction = alpha * (i - age + 1)
    return i + j - correction


def family_vertical_formula(age: int, early: Early, alpha: int) -> int:
    hai.validate_age(age)
    validate_early(early)
    validate_alpha(alpha)
    if age == 0:
        return early[0] - early[1]
    if age == 1:
        return early[1] - early[2]
    if age == 2:
        return early[2]
    return alpha


def family_parameters(age: int, early: Early, alpha: int) -> tuple[int, int, int]:
    hai.validate_age(age)
    validate_early(early)
    validate_alpha(alpha)
    return (early[age] if age < 3 else alpha), alpha, 0


def one(age: int) -> int:
    hai.validate_age(age)
    return 1


def middle_layer(i: int, j: int, age: int) -> int:
    """Positive rule in the overflow family but outside full symmetry."""
    return family_layer(i, j, age, (1, 1, 1), 1)


def alternating_omega(age: int) -> int:
    hai.validate_age(age)
    return 0 if age < 3 else age % 2


def alternating_alpha(age: int) -> int:
    hai.validate_age(age)
    return age % 2


def alternating_layer(i: int, j: int, age: int) -> int:
    """Positive zero-spike rule outside overflow-contained symmetry."""
    return hai.layer(i, j, age, alternating_omega, alternating_alpha, hai.zero)


def family_certificate() -> dict:
    families = (((0, 1, 2), 0), ((1, 1, 1), 1),
                ((4, 4, 4), 2), ((-3, 2, -8), -2))
    states_checked = ti_checked = tj_checked = tg_checked = 0
    recoveries = 0
    cross_nonzero_by_family = [0] * len(families)
    for early, alpha in families:
        def rule(i: int, j: int, age: int, values=early, slope=alpha) -> int:
            return family_layer(i, j, age, values, slope)

        for age in range(13):
            recovered = hai.recovered_parameters(rule, age)
            require(recovered == family_parameters(age, early, alpha),
                    (early, alpha, age, recovered))
            recoveries += 1
        for n in range(3, FORMULA_MAX_ORDER + 1):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    layer = rule(*state)
                    require(layer >= 1, (early, alpha, state, layer))
                    vertical = hai.vertical_jump(rule, state)
                    expected_vertical = (family_vertical_formula(age, early, alpha)
                                         if age <= i else 0)
                    require(vertical == expected_vertical,
                            (early, alpha, state, vertical, expected_vertical))
                    require(hai.horizontal_jump(rule, "T_i", state) == 1 and
                            hai.horizontal_age_change(rule, "T_i", state) == 0,
                            (early, alpha, state))
                    ti_checked += 1
                    states_checked += 1
                    tg_before = hai.horizontal_jump(rule, "T_g", state)
                    tg_after = hai.horizontal_jump(rule, "T_g", (i, j, age + 1))
                    expected_overflow_horizontal = 2 - alpha
                    if age <= i or age == i + 1:
                        require(tg_before == expected_overflow_horizontal,
                                (early, alpha, state, tg_before))
                    else:
                        require(tg_before == 2, (early, alpha, state, tg_before))
                    if age < i or age == i:
                        require(tg_after == tg_before, (early, alpha, state))
                    elif age == i + 1:
                        require(tg_after - tg_before == alpha,
                                (early, alpha, state, tg_before, tg_after))
                    else:
                        require((tg_before, tg_after) == (2, 2),
                                (early, alpha, state))
                    tg_checked += 1
                    if j >= i + 2:
                        kind = tj_square_kind(i, j, age)
                        before = hai.horizontal_jump(rule, "T_j", state)
                        after = hai.horizontal_jump(rule, "T_j", (i, j, age + 1))
                        change = after - before
                        if age <= i or age == i + 1:
                            require(before == 1 - alpha,
                                    (early, alpha, state, before))
                        else:
                            require(before == 1, (early, alpha, state, before))
                        if kind in ("interior", "last"):
                            require(change == 0, (early, alpha, state, change))
                        elif kind == "cross":
                            require(change == alpha, (early, alpha, state, change))
                        else:
                            require(change == 0, (early, alpha, state, change))
                        tj_checked += 1
    # Count cross leakage separately without hiding it in the general checks.
    for index, (early, alpha) in enumerate(families):
        def rule(i: int, j: int, age: int, values=early, slope=alpha) -> int:
            return family_layer(i, j, age, values, slope)
        for n in range(3, FORMULA_MAX_ORDER + 1):
            for i in range(2, n - 1):
                for j in range(i + 2, n):
                    age = n - j - 1
                    if age == i + 1:
                        change = observed_tj_age_change(rule, (i, j, age))
                        cross_nonzero_by_family[index] += change != 0
    require(states_checked == 4 * 32509 and ti_checked == states_checked and
            tj_checked == 4 * 30856 and tg_checked == states_checked,
            (states_checked, ti_checked, tj_checked, tg_checked))
    require(recoveries == 52 and
            cross_nonzero_by_family == [0, 729, 729, 729],
            (recoveries, cross_nonzero_by_family))
    require(family_layer(2, 3, 0, (5, 0, 0), 0) == 0, "early positivity boundary")
    require(family_layer(7, 8, 0, (0, 0, 0), 3) == 0, "alpha positivity boundary")
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "explicit_positive_families_checked": len(families),
        "family_states_checked": states_checked,
        "family_Ti_naive_and_age_invariant_edges_checked": ti_checked,
        "family_Tj_squares_checked": tj_checked,
        "family_Tg_squares_checked": tg_checked,
        "three_point_parameter_recoveries": recoveries,
        "cross_nonzero_changes_by_family": cross_nonzero_by_family,
        "internal_and_last_Tj_age_invariant": True,
        "cross_Tj_and_Tg_age_change_equals_alpha": True,
        "late_NE_jump_equals_alpha": True,
        "positivity_iff_early_at_most_4_and_alpha_at_most_2": True,
        "full_subfamily_within_this_family_iff_alpha_zero": True,
        "saved_target_read": False,
    }


def trichotomy_certificate() -> dict:
    counts = {kind: 0 for kind in KINDS}
    rules = {
        "spike": hai.spike_layer,
        "middle": middle_layer,
        "alternating": alternating_layer,
        "full": hai.full_layer,
    }
    nonzero = {name: {kind: 0 for kind in KINDS} for name in rules}
    values = {name: {kind: set() for kind in KINDS} for name in rules}
    general_checked = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 2, n):
                age = n - j - 1
                state = i, j, age
                kind = tj_square_kind(i, j, age)
                counts[kind] += 1
                observed = observed_tj_age_change(hai.general_layer, state)
                closed = tj_age_change_formula(i, j, age, hai.general_omega,
                                               hai.general_alpha)
                require(observed == closed, (state, observed, closed))
                general_checked += 1
                for name, rule in rules.items():
                    change = observed_tj_age_change(rule, state)
                    values[name][kind].add(change)
                    nonzero[name][kind] += change != 0
    require(counts == {"interior": 16618, "last": 756,
                       "cross": 729, "stable": 12753}, counts)
    require(general_checked == 30856, general_checked)
    require(nonzero == {
        "spike": {"interior": 0, "last": 756, "cross": 729, "stable": 0},
        "middle": {"interior": 0, "last": 0, "cross": 729, "stable": 0},
        "alternating": {"interior": 16618, "last": 756,
                        "cross": 378, "stable": 0},
        "full": {"interior": 0, "last": 0, "cross": 0, "stable": 0},
    }, nonzero)
    require(all(hai.boundary_spike(age, alternating_omega, alternating_alpha) == 0
                for age in range(2, 61)), "alternating spikes")
    require(all(hai.boundary_spike(age, one, one) == 0
                for age in range(2, 61)), "middle spikes")
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "general_Tj_age_change_formula_checked": general_checked,
        "squares_by_kind": counts,
        "nonzero_changes_by_rule_and_kind": nonzero,
        "signed_changes_by_rule_and_kind": {
            name: {kind: sorted(values[name][kind]) for kind in KINDS}
            for name in rules
        },
        "interior_invariance_iff_alpha_constant": True,
        "last_invariance_iff_omega_next_equals_alpha_current": True,
        "cross_invariance_iff_late_omega_zero": True,
        "under_internal_invariance_last_change_is_minus_spike": True,
        "alternating_rule_has_zero_spikes_but_fails_internal_and_last_invariance": True,
        "middle_rule_fails_only_cross_invariance": True,
        "strict_symmetry_chain_proved": True,
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    paths: dict[State, str] = {}
    actual_counts = {kind: 0 for kind in KINDS}
    for n in range(3, DIRECT_MAX_ORDER + 1):
        census = asow.pair_census(n, direct=True, include_records=True)
        for record in census["records"]:
            state = record["pair_i"], record["pair_j"], record["age"]
            i, j, age = state
            word = record["path_word"]
            target = asf.cross_pair_target(n, i, j)
            require(hnc.order(state) == n and research.area(word) == 4 and
                    research.path_cells(word) == asow.pair_cells(i, j) and
                    gsp.path_from_partition(n, target) == word and
                    gsp.root_filter_partition(n, word) == target,
                    (state, word, target))
            require(all(rule(*state) >= 1 for rule in
                        (hai.spike_layer, hai.full_layer, middle_layer,
                         alternating_layer)), state)
            paths[state] = word
            if j >= i + 2:
                actual_counts[tj_square_kind(i, j, age)] += 1
    require(len(paths) == 165, len(paths))
    require(actual_counts == {"interior": 86, "last": 12,
                              "cross": 9, "stable": 13}, actual_counts)

    def record(states: list[State], rules: dict[str, LayerRule]) -> dict:
        require(all(state in paths for state in states), states)
        layers = {name: [rule(*state) for state in states]
                  for name, rule in rules.items()}
        jumps = {name: [values[1] - values[0], values[3] - values[2]]
                 for name, values in layers.items()}
        return {
            "states_P_H_UP_UH": [list(state) for state in states],
            "orders_P_H_UP_UH": [hnc.order(state) for state in states],
            "words_P_H_UP_UH": [paths[state] for state in states],
            "layers_by_rule": layers,
            "Tj_jump_before_after_NE_by_rule": jumps,
        }

    last = record([(3, 5, 3), (4, 5, 3), (3, 5, 4), (4, 5, 4)],
                  {"middle": middle_layer, "spike": hai.spike_layer})
    require(last["orders_P_H_UP_UH"] == [9, 9, 10, 10], last)
    require(last["layers_by_rule"] == {"middle": [7, 7, 8, 8],
                                      "spike": [7, 8, 8, 8]}, last)
    require(last["Tj_jump_before_after_NE_by_rule"] ==
            {"middle": [0, 0], "spike": [1, 0]}, last)
    cross = record([(3, 5, 4), (4, 5, 4), (3, 5, 5), (4, 5, 5)],
                   {"middle": middle_layer})
    require(cross["orders_P_H_UP_UH"] == [10, 10, 11, 11] and
            cross["layers_by_rule"]["middle"] == [8, 8, 8, 9] and
            cross["Tj_jump_before_after_NE_by_rule"]["middle"] == [0, 1], cross)
    alternating = record([(3, 5, 2), (4, 5, 2), (3, 5, 3), (4, 5, 3)],
                         {"alternating": alternating_layer})
    require(alternating["orders_P_H_UP_UH"] == [8, 8, 9, 9] and
            alternating["layers_by_rule"]["alternating"] == [8, 9, 7, 7] and
            alternating["Tj_jump_before_after_NE_by_rule"]["alternating"] == [1, 0],
            alternating)
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_Tj_squares_by_kind": actual_counts,
        "path_area_cells_area_and_partition_inverse_checked": True,
        "all_four_explicit_rules_positive_on_every_actual_path": True,
        "last_overflow_middle_vs_spike_square": last,
        "middle_stable_to_cross_leakage_square": cross,
        "zero_spike_alternating_internal_failure_square": alternating,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    family = family_certificate()
    trichotomy = trichotomy_certificate()
    direct = direct_path_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-horizontal-boundary-symmetry-round147-v1",
            "round": 147, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "Tj_square_trichotomy_proved": True,
            "overflow_contained_symmetry_family_classified_arbitrary_order": True,
            "strict_four_level_symmetry_chain_proved": True,
            "stable_calibration_remains_an_assumption": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "Ti_invariant_base": "round146: H=omega(a)+alpha(a)*(i-r(a)) on overflow; H=0 stable",
            "interior_square": "a<i; both ages have wholly overflow Tj edges",
            "last_square": "a=i>=2; old edge overflow, new edge stable-to-overflow",
            "cross_square": "a=i+1>=3; old edge stable-to-overflow, new edge stable",
            "stable_square": "a>i+1; both old and new Tj edges stable",
            "horizontal_age_change": "Tj jump after U minus Tj jump before U",
            "overflow_contained_symmetry": "all interior and last Tj squares are age invariant",
        },
        "arbitrary_order_theorems": {
            "interior_change_is_alpha_a_minus_alpha_next": True,
            "last_change_is_alpha_a_minus_omega_next": True,
            "cross_change_is_omega_a": True,
            "stable_change_is_zero": True,
            "overflow_contained_class_iff_alpha_constant_and_late_omega_equals_alpha": True,
            "overflow_contained_class_has_zero_spikes_and_late_NE_jump_alpha": True,
            "full_subclass_within_overflow_contained_class_iff_alpha_zero": True,
            "zero_spikes_are_weaker_than_overflow_contained_symmetry": True,
            "strict_full_overflow_zero_spike_Ti_chain": True,
            "actual_target_rule_follows": False,
        },
        "family_certificate": family,
        "trichotomy_certificate": trichotomy,
        "direct_path_certificate": direct,
        "summary": {
            "formula_general_Tj_squares": trichotomy["general_Tj_age_change_formula_checked"],
            "formula_interior_Tj_squares": trichotomy["squares_by_kind"]["interior"],
            "formula_last_Tj_squares": trichotomy["squares_by_kind"]["last"],
            "formula_cross_Tj_squares": trichotomy["squares_by_kind"]["cross"],
            "formula_stable_Tj_squares": trichotomy["squares_by_kind"]["stable"],
            "formula_middle_cross_changes": trichotomy[
                "nonzero_changes_by_rule_and_kind"]["middle"]["cross"],
            "formula_alternating_cross_changes": trichotomy[
                "nonzero_changes_by_rule_and_kind"]["alternating"]["cross"],
            "formula_family_states": family["family_states_checked"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_actual_Tj_squares": sum(direct["actual_Tj_squares_by_kind"].values()),
            "saved_target_read": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "symmetry_conditions_are_assumptions_not_target_free_path_geometry_conclusions": True,
            "overflow_contained_symmetry_is_stronger_than_zero_spikes": True,
            "cross_invariance_is_not_needed_to_kill_spikes": True,
            "middle_rule_is_a_formal_example_not_a_natural_statistic": True,
            "old_round144_obstruction_logically_covers_zero_spike_subclasses": True,
            "old_round144_audit_was_not_rerun_or_relabelled_as_new": True,
            "no_saved_target_viability_claim_for_any_explicit_rule": True,
            "finite_replay_ranges_are_not_theorem_bounds": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def write_new(result: dict, output: Path) -> None:
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()},
                     ensure_ascii=False, indent=2))


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output")
    action.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
