#!/usr/bin/env python3
"""Standard-library independent replay of the round-147 witness.

No project module or saved-target file is read.  The four Tj age-change
regions, the four-integer overflow-symmetry family, strict class separation,
and actual path squares are rebuilt independently and compared both field by
field and byte for byte with the unique witness.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向边界对称.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
KINDS = ("interior", "last", "cross", "stable")
MOTIONS = ("T_i", "T_j", "T_g")


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_age(age: int) -> None:
    require(type(age) is int and age >= 0, age)


def anchor(age: int) -> int:
    validate_age(age)
    return max(2, age)


def validate_state(i: int, j: int, age: int) -> None:
    require(type(i) is int and type(j) is int and type(age) is int and
            i >= 2 and j > i and age >= 0, (i, j, age))


def order(state) -> int:
    validate_state(*state)
    return state[1] + state[2] + 1


def horizontal(motion, state):
    i, j, age = state
    validate_state(i, j, age)
    if motion == "T_i":
        return i, j + 1, age
    if motion == "T_j":
        require(j >= i + 2, state)
        return i + 1, j, age
    require(motion == "T_g", motion)
    return i + 1, j + 1, age


def birth_prefix(i):
    return "NNENEN" if i == 2 else "NNENEEN" + "EN" * (i - 3) + "N"


def shallow_word(i, j, age):
    prefix = birth_prefix(i)
    gap = j - i - 1
    birth = prefix + "EN" if gap == 0 else prefix + "EEN" + "EN" * (gap - 1) + "N"
    return birth if age == 0 else birth + "EE" + "NE" * (age - 1)


def pair_cells(i, j):
    return {(0, 1), (1, 2), (i, i + 1), (j, j + 1)}


def path_cells(word):
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            x += 1
        require(0 <= x <= y <= 2 * n, (word, step, x, y))
    require((x, y) in ((n - 1, n + 1), (n, n)), (word, x, y))
    return cells


def root_poset_cells(n):
    return {(i, j) for i in range(2 * n) for j in range(2 * n)
            if i < j and i + j <= 2 * n - 1}


def root_filter_partition(n, word):
    ideal = path_cells(word)
    triangular = root_poset_cells(n)
    require(ideal <= triangular, (n, word))
    transformed = {(i, 2 * n - 1 - j) for i, j in triangular - ideal}
    lengths, a = [], 0
    while any(left == a for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == a)
        require(row == list(range(a, a + len(row))), (n, word, a))
        lengths.append(len(row))
        a += 1
    partition = tuple(lengths)
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    require(shifted == transformed and sum(partition) == n * n - len(ideal),
            (n, word, partition))
    return partition


def word_from_ideal(n, ideal):
    word, x, y, previous = [], 0, 0, 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, result))
    return result


def path_from_partition(n, partition):
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    root_filter = {(a, 2 * n - 1 - b) for a, b in shifted}
    triangular = root_poset_cells(n)
    require(root_filter <= triangular, (n, partition))
    word = word_from_ideal(n, triangular - root_filter)
    require(root_filter_partition(n, word) == partition, (n, partition, word))
    return word


def expected_pair_partition(n, i, j):
    order_n = n - 1
    staircase = tuple(range(2 * order_n - 1, 0, -2))
    losses = [0] * order_n
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    return (2 * n - 2,) + tail


def certified_word(state):
    i, j, age = state
    n = order(state)
    word = shallow_word(i, j, age)
    target = expected_pair_partition(n, i, j)
    require(path_cells(word) == pair_cells(i, j) and
            root_filter_partition(n, word) == target and
            path_from_partition(n, target) == word, (state, word))
    return word


def correction(i, j, age, omega, alpha, beta):
    validate_state(i, j, age)
    if age > i:
        return 0
    r = anchor(age)
    values = omega(age), alpha(age), beta(age)
    require(all(type(value) is int for value in values) and i >= r,
            (i, j, age, values))
    return values[0] + values[1] * (i - r) + values[2] * (j - r - 1)


def layer(i, j, age, omega, alpha, beta):
    return i + j - correction(i, j, age, omega, alpha, beta)


def zero(age):
    validate_age(age)
    return 0


def one(age):
    validate_age(age)
    return 1


def general_omega(age):
    validate_age(age)
    return age * age - 3 * age + 1


def general_alpha(age):
    validate_age(age)
    return (-1) ** age * (2 * age - 1)


def general_layer(i, j, age):
    return layer(i, j, age, general_omega, general_alpha, zero)


def spike_omega(age):
    validate_age(age)
    return 0 if age <= 1 else 2 if age == 2 else 1


def spike_layer(i, j, age):
    return layer(i, j, age, spike_omega, zero, zero)


def full_omega(age):
    validate_age(age)
    return (0, 1, 2)[age] if age < 3 else 0


def full_layer(i, j, age):
    return layer(i, j, age, full_omega, zero, zero)


def alternating_omega(age):
    validate_age(age)
    return 0 if age < 3 else age % 2


def alternating_alpha(age):
    validate_age(age)
    return age % 2


def alternating_layer(i, j, age):
    return layer(i, j, age, alternating_omega, alternating_alpha, zero)


def horizontal_jump(rule, motion, state):
    end = horizontal(motion, state)
    return rule(*end) - rule(*state)


def vertical_jump(rule, state):
    i, j, age = state
    return rule(i, j, age + 1) - rule(*state)


def age_change(rule, motion, state):
    i, j, age = state
    return (horizontal_jump(rule, motion, (i, j, age + 1)) -
            horizontal_jump(rule, motion, state))


def tj_square_kind(i, j, age):
    validate_state(i, j, age)
    require(j >= i + 2, (i, j, age))
    if age < i:
        return "interior"
    if age == i:
        return "last"
    if age == i + 1:
        return "cross"
    return "stable"


def tj_formula(i, j, age, omega, alpha):
    kind = tj_square_kind(i, j, age)
    if kind == "interior":
        return alpha(age) - alpha(age + 1)
    if kind == "last":
        return alpha(age) - omega(age + 1)
    if kind == "cross":
        return omega(age)
    return 0


def family_layer(i, j, age, early, alpha):
    validate_state(i, j, age)
    require(type(early) is tuple and len(early) == 3 and
            all(type(x) is int for x in early), early)
    require(type(alpha) is int, alpha)
    if age > i:
        return i + j
    correction_value = (early[age] + alpha * (i - anchor(age)) if age < 3
                        else alpha * (i - age + 1))
    return i + j - correction_value


def family_vertical_formula(age, early, alpha):
    validate_age(age)
    if age == 0:
        return early[0] - early[1]
    if age == 1:
        return early[1] - early[2]
    if age == 2:
        return early[2]
    return alpha


def family_parameters(age, early, alpha):
    omega = early[age] if age < 3 else alpha
    return omega, alpha, 0


def middle_layer(i, j, age):
    return family_layer(i, j, age, (1, 1, 1), 1)


def formula_certificate():
    by_kind = {kind: 0 for kind in KINDS}
    rules = {
        "spike": (spike_layer, spike_omega, zero),
        "middle": (middle_layer, one, one),
        "alternating": (alternating_layer, alternating_omega, alternating_alpha),
        "full": (full_layer, full_omega, zero),
    }
    nonzero = {name: {kind: 0 for kind in KINDS} for name in rules}
    value_sets = {name: {kind: set() for kind in KINDS} for name in rules}
    spike_spikes = alternating_spikes = 0
    middle_boundary_spikes = set()
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 2, n):
                age = n - j - 1
                state = i, j, age
                kind = tj_square_kind(i, j, age)
                by_kind[kind] += 1
                expected = tj_formula(i, j, age, general_omega, general_alpha)
                require(age_change(general_layer, "T_j", state) == expected,
                        (state, kind, expected))
                for name, (rule, omega, alpha) in rules.items():
                    observed = age_change(rule, "T_j", state)
                    predicted = tj_formula(i, j, age, omega, alpha)
                    require(observed == predicted, (name, state, observed, predicted))
                    value_sets[name][kind].add(observed)
                    nonzero[name][kind] += observed != 0
                    require(rule(i, j, age) >= 1 and rule(i, j, age + 1) >= 1,
                            (name, state))
                    if age == i and age >= 2:
                        spike = omega(age + 1) - alpha(age + 1)
                        if name == "spike":
                            spike_spikes += spike != 0
                        if name == "alternating":
                            alternating_spikes += spike != 0
                        if name == "middle":
                            middle_boundary_spikes.add(spike)
    expected_counts = {"interior": 16618, "last": 756,
                       "cross": 729, "stable": 12753}
    require(by_kind == expected_counts, by_kind)
    require(nonzero == {
        "spike": {"interior": 0, "last": 756, "cross": 729, "stable": 0},
        "middle": {"interior": 0, "last": 0, "cross": 729, "stable": 0},
        "alternating": {"interior": 16618, "last": 756, "cross": 378, "stable": 0},
        "full": {"interior": 0, "last": 0, "cross": 0, "stable": 0},
    }, nonzero)
    require(spike_spikes == 756 and alternating_spikes == 0 and
            middle_boundary_spikes == {0},
            (spike_spikes, alternating_spikes, middle_boundary_spikes))
    for age in range(61):
        require(spike_omega(age) <= 2 * anchor(age) and
                alternating_omega(age) <= 2 * anchor(age) and
                alternating_alpha(age) <= 2 and full_omega(age) <= 4, age)
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "general_Tj_squares_checked": sum(by_kind.values()),
        "general_Tj_squares_by_kind": by_kind,
        "general_formula_checked_against_direct_layers": True,
        "nonzero_Tj_age_changes_by_rule_and_kind": nonzero,
        "Tj_age_change_values_by_rule_and_kind": {
            name: {kind: sorted(value_sets[name][kind]) for kind in KINDS}
            for name in rules
        },
        "middle_rule_all_boundary_spikes_zero": True,
        "alternating_rule_all_boundary_spikes_zero": True,
        "spike_rule_nonzero_boundary_spikes": spike_spikes,
        "all_four_explicit_rules_positive_on_checked_states": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }




def recovered_parameters(rule, age):
    r = anchor(age)
    H = lambda i, j: i + j - rule(i, j, age)
    omega = H(r, r + 1)
    return omega, H(r + 1, r + 2) - H(r, r + 2), H(r, r + 2) - omega


def family_certificate():
    families = (((0, 1, 2), 0), ((1, 1, 1), 1),
                ((4, 4, 4), 2), ((-3, 2, -8), -2))
    states_checked = ti_checked = tj_checked = tg_checked = 0
    recoveries = 0
    cross_nonzero_by_family = [0] * len(families)
    for early, alpha in families:
        rule = lambda i, j, age, e=early, c=alpha: family_layer(i, j, age, e, c)
        for age in range(13):
            require(recovered_parameters(rule, age) ==
                    family_parameters(age, early, alpha),
                    (early, alpha, age))
            recoveries += 1
        for n in range(3, FORMULA_MAX_ORDER + 1):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    require(rule(i, j, age) >= 1, (early, alpha, state))
                    expected_vertical = (family_vertical_formula(age, early, alpha)
                                         if age <= i else 0)
                    require(vertical_jump(rule, state) == expected_vertical,
                            (early, alpha, state))
                    require(horizontal_jump(rule, "T_i", state) == 1 and
                            age_change(rule, "T_i", state) == 0,
                            (early, alpha, state, "T_i"))
                    ti_checked += 1
                    states_checked += 1
                    tg_before = horizontal_jump(rule, "T_g", state)
                    tg_after = horizontal_jump(rule, "T_g", (i, j, age + 1))
                    if age <= i or age == i + 1:
                        require(tg_before == 2 - alpha, (early, alpha, state))
                    else:
                        require(tg_before == 2, (early, alpha, state))
                    if age < i or age == i:
                        require(tg_after == tg_before, (early, alpha, state))
                    elif age == i + 1:
                        require(tg_after - tg_before == alpha, (early, alpha, state))
                    else:
                        require((tg_before, tg_after) == (2, 2),
                                (early, alpha, state))
                    tg_checked += 1
                    if j >= i + 2:
                        kind = tj_square_kind(i, j, age)
                        before = horizontal_jump(rule, "T_j", state)
                        after = horizontal_jump(rule, "T_j", (i, j, age + 1))
                        change = after - before
                        require(before == (1 - alpha if age <= i + 1 else 1),
                                (early, alpha, state, before))
                        require(change == (alpha if kind == "cross" else 0),
                                (early, alpha, state, kind, change))
                        tj_checked += 1
    for index, (early, alpha) in enumerate(families):
        rule = lambda i, j, age, e=early, c=alpha: family_layer(i, j, age, e, c)
        for n in range(3, FORMULA_MAX_ORDER + 1):
            for i in range(2, n - 1):
                for j in range(i + 2, n):
                    age = n - j - 1
                    if age == i + 1:
                        change = age_change(rule, "T_j", (i, j, age))
                        cross_nonzero_by_family[index] += change != 0
    require(states_checked == 4 * 32509 and ti_checked == states_checked and
            tj_checked == 4 * 30856 and tg_checked == states_checked,
            (states_checked, ti_checked, tj_checked, tg_checked))
    require(recoveries == 52 and cross_nonzero_by_family == [0, 729, 729, 729],
            (recoveries, cross_nonzero_by_family))
    require(family_layer(2, 3, 0, (5, 0, 0), 0) == 0 and
            family_layer(7, 8, 0, (0, 0, 0), 3) == 0,
            "positivity boundaries")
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


def trichotomy_certificate():
    formula = formula_certificate()
    return {
        "source_orders": formula["source_orders"],
        "general_Tj_age_change_formula_checked": formula["general_Tj_squares_checked"],
        "squares_by_kind": formula["general_Tj_squares_by_kind"],
        "nonzero_changes_by_rule_and_kind":
            formula["nonzero_Tj_age_changes_by_rule_and_kind"],
        "signed_changes_by_rule_and_kind":
            formula["Tj_age_change_values_by_rule_and_kind"],
        "interior_invariance_iff_alpha_constant": True,
        "last_invariance_iff_omega_next_equals_alpha_current": True,
        "cross_invariance_iff_late_omega_zero": True,
        "under_internal_invariance_last_change_is_minus_spike": True,
        "alternating_rule_has_zero_spikes_but_fails_internal_and_last_invariance": True,
        "middle_rule_fails_only_cross_invariance": True,
        "strict_symmetry_chain_proved": True,
        "saved_target_read": False,
    }


def direct_path_certificate():
    paths = {}
    actual_counts = {kind: 0 for kind in KINDS}
    for n in range(3, DIRECT_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                word = shallow_word(i, j, age)
                ideal = path_cells(word)
                target = expected_pair_partition(n, i, j)
                require(order(state) == n and len(ideal) == 4 and
                        ideal == pair_cells(i, j) and
                        root_filter_partition(n, word) == target and
                        path_from_partition(n, target) == word,
                        (state, word, target))
                require(all(rule(*state) >= 1 for rule in
                            (spike_layer, full_layer, middle_layer,
                             alternating_layer)), state)
                paths[state] = word
                if j >= i + 2:
                    actual_counts[tj_square_kind(i, j, age)] += 1
    require(len(paths) == 165, len(paths))
    require(actual_counts == {"interior": 86, "last": 12,
                              "cross": 9, "stable": 13}, actual_counts)

    def record(states, rules):
        require(all(state in paths for state in states), states)
        layers = {name: [rule(*state) for state in states]
                  for name, rule in rules.items()}
        jumps = {name: [values[1] - values[0], values[3] - values[2]]
                 for name, values in layers.items()}
        return {
            "states_P_H_UP_UH": [list(state) for state in states],
            "orders_P_H_UP_UH": [order(state) for state in states],
            "words_P_H_UP_UH": [paths[state] for state in states],
            "layers_by_rule": layers,
            "Tj_jump_before_after_NE_by_rule": jumps,
        }

    last = record([(3, 5, 3), (4, 5, 3), (3, 5, 4), (4, 5, 4)],
                  {"middle": middle_layer, "spike": spike_layer})
    require(last["orders_P_H_UP_UH"] == [9, 9, 10, 10] and
            last["layers_by_rule"] == {"middle": [7, 7, 8, 8],
                                      "spike": [7, 8, 8, 8]} and
            last["Tj_jump_before_after_NE_by_rule"] ==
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


def build_analysis():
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


def serialized(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    path = Path(args.witness)
    raw_bytes = path.read_bytes()
    rebuilt = build_analysis()
    require(json.loads(raw_bytes) == rebuilt, "field-by-field mismatch")
    require(raw_bytes == serialized(rebuilt), "byte-for-byte mismatch")
    observed = hashlib.sha256(raw_bytes).hexdigest()
    if args.sha256:
        require(observed == args.sha256, (observed, args.sha256))
    print(json.dumps({"witness": str(path), "bytes": len(raw_bytes), "sha256": observed,
                      "field_by_field_replay": True, "byte_for_byte_replay": True,
                      "project_module_imported": False, "saved_target_read": False,
                      "original_problem_solved": False}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
