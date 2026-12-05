#!/usr/bin/env python3
"""Standard-library independent replay of the round-148 saturation witness.

No project module or saved-target file is read.  Path words, area ideals,
root-filter partitions, cap transport, core cylinders and actual squares are
rebuilt independently and compared field by field and byte for byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区顶层饱和几何.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
DIRECT_SQUARE_MAX_ORDER = 11
CAP_PARAMETERS = (0, 1, 2, 3, 4)
KINDS = ("interior", "last", "cross", "stable")
MOTIONS = ("T_i", "T_j", "T_g")


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def validate_age(age):
    require(type(age) is int and age >= 0, age)


def validate_cap(cap):
    require(type(cap) is int, cap)


def validate_state(i, j, age):
    require(type(i) is int and type(j) is int and type(age) is int and
            i >= 2 and j > i and age >= 0, (i, j, age))


def order(state):
    validate_state(*state)
    return state[1] + state[2] + 1


def horizontal(motion, state):
    i, j, age = state
    validate_state(i, j, age)
    require(motion in MOTIONS, motion)
    if motion == "T_i":
        return i, j + 1, age
    if motion == "T_j":
        require(j >= i + 2, state)
        return i + 1, j, age
    return i + 1, j + 1, age


def birth_word(i, j):
    validate_state(i, j, 0)
    prefix = "NNENEN" if i == 2 else "NNENEEN" + "EN" * (i - 3) + "N"
    gap = j - i - 1
    return prefix + ("EN" if gap == 0 else "EEN" + "EN" * (gap - 1) + "N")


def shallow_word(i, j, age):
    validate_state(i, j, age)
    suffix = "" if age == 0 else "EE" + "NE" * (age - 1)
    return birth_word(i, j) + suffix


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
    tail_order = n - 1
    staircase = tuple(range(2 * tail_order - 1, 0, -2))
    losses = [0] * tail_order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    return (2 * n - 2,) + tail


def partition_losses(n, i, j):
    partition = expected_pair_partition(n, i, j)
    require(partition[0] == 2 * n - 2 and sum(partition) == n * n - 4,
            (n, i, j, partition))
    tail_order = n - 1
    staircase = tuple(range(2 * tail_order - 1, 0, -2))
    tail = partition[1:] + (0,) * (tail_order - len(partition[1:]))
    return tuple(part - value for part, value in zip(staircase, tail))


def cap_correction(i, j, age, cap):
    validate_state(i, j, age)
    validate_cap(cap)
    return max(0, i - age + cap - 1)


def cap_layer(i, j, age, cap):
    return i + j - cap_correction(i, j, age, cap)


def direct_cap_layer(i, j, age, cap):
    validate_state(i, j, age)
    validate_cap(cap)
    return min(i + j, order((i, j, age)) - cap)


def saturated_layer(i, j, age):
    return cap_layer(i, j, age, 2)


def family_saturation(i, j, age):
    validate_state(i, j, age)
    if age > i:
        return i + j
    correction = ((3, 2, 1)[age] + i - 2) if age < 3 else i - age + 1
    return i + j - correction


def cap_vertical_formula(i, j, age, cap):
    validate_state(i, j, age)
    validate_cap(cap)
    return int(age <= i + cap - 2)


def cap_horizontal_formula(motion, i, j, age, cap):
    validate_state(i, j, age)
    validate_cap(cap)
    require(motion in MOTIONS, motion)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        require(j >= i + 2, (i, j, age))
        return int(age >= i + cap)
    return 1 + int(age >= i + cap)


def cap_age_change_formula(i, j, age, cap):
    validate_state(i, j, age)
    validate_cap(cap)
    require(j >= i + 2, (i, j, age))
    return int(age == i + cap - 1)


def horizontal_jump(rule, motion, state):
    return rule(*horizontal(motion, state)) - rule(*state)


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


def saturated_omega(age):
    validate_age(age)
    return 3 - age if age < 3 else 1


def recovered_parameters(rule, age):
    validate_age(age)
    r = max(2, age)
    H = lambda i, j: i + j - rule(i, j, age)
    omega = H(r, r + 1)
    return omega, H(r + 1, r + 2) - H(r, r + 2), H(r, r + 2) - omega


def cap_certificate():
    state_checks = vertical_checks = ti_checks = tj_checks = tg_checks = 0
    stable_failures = {str(c): 0 for c in CAP_PARAMETERS}
    nonpositive = {str(c): 0 for c in CAP_PARAMETERS}
    minima = {str(c): direct_cap_layer(2, 3, 0, c) for c in CAP_PARAMETERS}
    changes = {str(c): {kind: 0 for kind in KINDS} for c in CAP_PARAMETERS}
    change_values = {str(c): {kind: set() for kind in KINDS} for c in CAP_PARAMETERS}
    saturation_states = saturation_overflow = saturation_family_matches = 0
    saturation_vertical = {0: 0, 1: 0}
    saturation_tj = {0: 0, 1: 0}
    saturation_tg = {1: 0, 2: 0}
    saturation_tg_changes = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                sat = saturated_layer(*state)
                require(sat == direct_cap_layer(i, j, age, 2) == min(i + j, n - 2) ==
                        family_saturation(i, j, age) and sat >= 1, (state, sat))
                saturation_states += 1
                saturation_family_matches += 1
                saturation_overflow += age <= i
                vertical = vertical_jump(saturated_layer, state)
                require(vertical == int(age <= i), (state, vertical))
                saturation_vertical[vertical] += 1
                tg_change = age_change(saturated_layer, "T_g", state)
                require(tg_change == int(age == i + 1), (state, tg_change))
                saturation_tg_changes += tg_change != 0
                for cap in CAP_PARAMETERS:
                    layer = cap_layer(*state, cap)
                    require(layer == direct_cap_layer(i, j, age, cap) ==
                            min(i + j, n - cap), (state, cap, layer))
                    key = str(cap)
                    minima[key] = min(minima[key], layer)
                    nonpositive[key] += layer < 1
                    if age >= i + 1 and layer != i + j:
                        stable_failures[key] += 1
                    rule = lambda x, y, a, value=cap: cap_layer(x, y, a, value)
                    observed_vertical = vertical_jump(rule, state)
                    closed_vertical = cap_vertical_formula(i, j, age, cap)
                    require(observed_vertical == closed_vertical,
                            (state, cap, observed_vertical, closed_vertical))
                    vertical_checks += 1
                    state_checks += 1
                    observed_ti = horizontal_jump(rule, "T_i", state)
                    require(observed_ti == cap_horizontal_formula("T_i", i, j, age, cap) == 1 and
                            age_change(rule, "T_i", state) == 0, (state, cap, observed_ti))
                    ti_checks += 1
                    observed_tg = horizontal_jump(rule, "T_g", state)
                    expected_tg = cap_horizontal_formula("T_g", i, j, age, cap)
                    require(observed_tg == expected_tg and age_change(rule, "T_g", state) ==
                            int(age == i + cap - 1), (state, cap, observed_tg, expected_tg))
                    tg_checks += 1
                    if cap == 2:
                        saturation_tg[observed_tg] += 1
                    if j >= i + 2:
                        kind = tj_square_kind(i, j, age)
                        observed_tj = horizontal_jump(rule, "T_j", state)
                        expected_tj = cap_horizontal_formula("T_j", i, j, age, cap)
                        change = age_change(rule, "T_j", state)
                        closed_change = cap_age_change_formula(i, j, age, cap)
                        require(observed_tj == expected_tj and change == closed_change,
                                (state, cap, observed_tj, expected_tj, change, closed_change))
                        changes[key][kind] += change != 0
                        change_values[key][kind].add(change)
                        tj_checks += 1
                        if cap == 2:
                            saturation_tj[observed_tj] += 1
    recoveries = 0
    for age in range(13):
        expected = (saturated_omega(age), 1, 0)
        require(recovered_parameters(saturated_layer, age) == expected,
                (age, recovered_parameters(saturated_layer, age)))
        recoveries += 1
    for age in range(2, 61):
        require(saturated_omega(age + 1) - 1 == 0, age)
    expected_changes = {
        "0": {"interior": 784, "last": 0, "cross": 0, "stable": 0},
        "1": {"interior": 0, "last": 756, "cross": 0, "stable": 0},
        "2": {"interior": 0, "last": 0, "cross": 729, "stable": 0},
        "3": {"interior": 0, "last": 0, "cross": 0, "stable": 702},
        "4": {"interior": 0, "last": 0, "cross": 0, "stable": 676},
    }
    require(changes == expected_changes, changes)
    require(stable_failures == {"0": 0, "1": 0, "2": 0, "3": 756, "4": 1485} and
            nonpositive == {"0": 0, "1": 0, "2": 0, "3": 0, "4": 1} and
            minima == {"0": 4, "1": 3, "2": 2, "3": 1, "4": 0},
            (stable_failures, nonpositive, minima))
    require((state_checks, vertical_checks, ti_checks, tj_checks, tg_checks) ==
            (5 * 32509, 5 * 32509, 5 * 32509, 5 * 30856, 5 * 32509),
            (state_checks, vertical_checks, ti_checks, tj_checks, tg_checks))
    require((saturation_states, saturation_family_matches, saturation_overflow) ==
            (32509, 32509, 18271) and saturation_vertical == {0: 14238, 1: 18271} and
            saturation_tj == {0: 18103, 1: 12753} and
            saturation_tg == {1: 19027, 2: 13482} and saturation_tg_changes == 756,
            (saturation_states, saturation_vertical, saturation_tj,
             saturation_tg, saturation_tg_changes))
    require(cap_layer(2, 3, 0, 4) == 0 and cap_layer(2, 3, 3, 3) == 4 != 5 and
            cap_age_change_formula(3, 5, 2, 0) == 1 and
            cap_age_change_formula(3, 5, 3, 1) == 1 and
            cap_age_change_formula(3, 5, 4, 2) == 1, "cap boundaries")
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "cap_parameters_checked": list(CAP_PARAMETERS),
        "cap_state_and_min_formula_checks": state_checks,
        "cap_vertical_edges_checked": vertical_checks,
        "cap_Ti_edges_checked": ti_checks,
        "cap_Tj_squares_checked": tj_checks,
        "cap_Tg_squares_checked": tg_checks,
        "stable_calibration_failures_by_cap": stable_failures,
        "nonpositive_layers_by_cap": nonpositive,
        "minimum_layers_by_cap": minima,
        "nonzero_Tj_changes_by_cap_and_kind": changes,
        "signed_Tj_changes_by_cap_and_kind": {
            cap: {kind: sorted(change_values[cap][kind]) for kind in KINDS}
            for cap in change_values},
        "saturation_states_checked": saturation_states,
        "saturation_overflow_states": saturation_overflow,
        "saturation_stable_states": saturation_states - saturation_overflow,
        "saturation_round147_family_matches": saturation_family_matches,
        "saturation_vertical_jump_counts": {str(k): v for k, v in saturation_vertical.items()},
        "saturation_Tj_jump_counts": {str(k): v for k, v in saturation_tj.items()},
        "saturation_Tg_jump_counts": {str(k): v for k, v in saturation_tg.items()},
        "saturation_nonzero_Tg_age_changes": saturation_tg_changes,
        "saturation_three_point_parameter_recoveries": recoveries,
        "stable_calibration_iff_cap_at_most_2": True,
        "positivity_iff_cap_at_most_3": True,
        "overflow_contained_symmetry_iff_cap_at_least_2": True,
        "unique_stable_positive_overflow_symmetric_cap_is_2": True,
        "saved_target_read": False,
    }


def core_certificate():
    checked = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 2, n):
                age = n - j - 1
                source = birth_word(i, j)
                target = birth_word(i + 1, j)
                suffix = "" if age == 0 else "EE" + "NE" * (age - 1)
                require(shallow_word(i, j, age) == source + suffix and
                        shallow_word(i + 1, j, age) == target + suffix, (i, j, age))
                losses = partition_losses(n, i, j)
                moved = partition_losses(n, i + 1, j)
                expected = [0] * (n - 1)
                expected[0] = expected[i - 1] = expected[j - 1] = 1
                expected_moved = [0] * (n - 1)
                expected_moved[0] = expected_moved[i] = expected_moved[j - 1] = 1
                require(losses == tuple(expected) and moved == tuple(expected_moved),
                        (n, i, j, losses, moved))
                require(partition_losses(n + 1, i, j)[i - 1] == 1 and
                        partition_losses(n + 1, i + 1, j)[i] == 1, (n, i, j))
                checked += 1
    require(checked == 30856, checked)
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "age_stripped_Tj_cores_checked": checked,
        "birth_factor_pair_is_age_independent": True,
        "root_filter_tail_loss_move_is_row_i_to_i_plus_1_at_fixed_j": True,
        "vertical_extension_preserves_both_loss_rows_i_and_j": True,
        "core_only_Tj_transport_implies_full_age_invariance": True,
        "within_round146_base_core_only_transport_forces_zero_late_alpha": True,
        "global_order_or_age_suffix_is_necessary_for_nontrivial_saturation": True,
        "saved_target_read": False,
    }


def direct_path_certificate():
    paths = {}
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
                        path_from_partition(n, target) == word and
                        saturated_layer(*state) == direct_cap_layer(i, j, age, 2),
                        (state, word, target))
                paths[state] = word
    require(len(paths) == 165, len(paths))
    counts = {kind: 0 for kind in KINDS}
    changes = {str(c): {kind: 0 for kind in KINDS} for c in CAP_PARAMETERS}
    birth_squares = ne_squares = 0
    for n in range(3, DIRECT_SQUARE_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 2, n):
                age = n - j - 1
                p, h, u, end = ((i, j, age), (i + 1, j, age),
                                (i, j, age + 1), (i + 1, j, age + 1))
                require(all(state in paths for state in (p, h, u, end)), (p, h, u, end))
                wp, wh, wu, we = (paths[state] for state in (p, h, u, end))
                suffix = "EE" if age == 0 else "NE"
                birth_squares += age == 0
                ne_squares += age >= 1
                require(wu == wp + suffix and we == wh + suffix and
                        wp == shallow_word(i, j, age) and wh == shallow_word(i + 1, j, age),
                        (p, wp, wh, wu, we))
                kind = tj_square_kind(i, j, age)
                counts[kind] += 1
                for cap in CAP_PARAMETERS:
                    rule = lambda x, y, a, value=cap: cap_layer(x, y, a, value)
                    jump_before = cap_layer(*h, cap) - cap_layer(*p, cap)
                    jump_after = cap_layer(*end, cap) - cap_layer(*u, cap)
                    change = jump_after - jump_before
                    require(change == cap_age_change_formula(i, j, age, cap) ==
                            age_change(rule, "T_j", p), (p, cap, change))
                    changes[str(cap)][kind] += change != 0
    require(counts == {"interior": 62, "last": 9, "cross": 6, "stable": 7} and
            sum(counts.values()) == 84 and (birth_squares, ne_squares) == (28, 56),
            (counts, birth_squares, ne_squares))
    expected_changes = {
        "0": {"interior": 12, "last": 0, "cross": 0, "stable": 0},
        "1": {"interior": 0, "last": 9, "cross": 0, "stable": 0},
        "2": {"interior": 0, "last": 0, "cross": 6, "stable": 0},
        "3": {"interior": 0, "last": 0, "cross": 0, "stable": 4},
        "4": {"interior": 0, "last": 0, "cross": 0, "stable": 2},
    }
    require(changes == expected_changes, changes)

    def square_record(state, caps):
        i, j, age = state
        states = [(i, j, age), (i + 1, j, age),
                  (i, j, age + 1), (i + 1, j, age + 1)]
        require(all(item in paths for item in states), states)
        layers = {str(cap): [cap_layer(*item, cap) for item in states] for cap in caps}
        jumps = {cap: [values[1] - values[0], values[3] - values[2]]
                 for cap, values in layers.items()}
        return {
            "states_P_H_UP_UH": [list(item) for item in states],
            "orders_P_H_UP_UH": [order(item) for item in states],
            "words_P_H_UP_UH": [paths[item] for item in states],
            "layers_by_cap": layers,
            "Tj_jump_before_after_U_by_cap": jumps,
        }

    internal = square_record((3, 5, 2), (0, 2))
    require(internal["layers_by_cap"] == {"0": [8, 8, 8, 9], "2": [6, 6, 7, 7]} and
            internal["Tj_jump_before_after_U_by_cap"] == {"0": [0, 1], "2": [0, 0]},
            internal)
    last = square_record((3, 5, 3), (1, 2))
    require(last["layers_by_cap"] == {"1": [8, 8, 8, 9], "2": [7, 7, 8, 8]} and
            last["Tj_jump_before_after_U_by_cap"] == {"1": [0, 1], "2": [0, 0]}, last)
    cross = square_record((3, 5, 4), (2,))
    require(cross["layers_by_cap"] == {"2": [8, 8, 8, 9]} and
            cross["Tj_jump_before_after_U_by_cap"] == {"2": [0, 1]}, cross)
    birth_states = [(2, 3, age) for age in range(4)]
    birth_orbit = {
        "states": [list(state) for state in birth_states],
        "orders": [order(state) for state in birth_states],
        "words": [paths[state] for state in birth_states],
        "saturated_layers": [saturated_layer(*state) for state in birth_states],
        "corrections": [cap_correction(*state, 2) for state in birth_states],
        "vertical_jumps": [vertical_jump(saturated_layer, state)
                           for state in birth_states[:3]],
    }
    require(birth_orbit["saturated_layers"] == [2, 3, 4, 5] and
            birth_orbit["corrections"] == [3, 2, 1, 0] and
            birth_orbit["vertical_jumps"] == [1, 1, 1], birth_orbit)
    cylinder_states = [(3, 5, age) for age in (3, 4, 5)]
    cylinder = {
        "states": [list(state) for state in cylinder_states],
        "source_birth_word_repeated": [birth_word(3, 5)] * 3,
        "target_birth_word_repeated": [birth_word(4, 5)] * 3,
        "full_words": [paths[state] for state in cylinder_states],
        "saturated_Tj_jumps": [horizontal_jump(saturated_layer, "T_j", state)
                               for state in cylinder_states],
        "global_orders": [order(state) for state in cylinder_states],
    }
    require(cylinder["saturated_Tj_jumps"] == [0, 0, 1] and
            cylinder["global_orders"] == [9, 10, 11] and
            len(set(cylinder["source_birth_word_repeated"])) == 1 and
            len(set(cylinder["target_birth_word_repeated"])) == 1, cylinder)
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "square_source_orders": [3, DIRECT_SQUARE_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_complete_Tj_squares_checked": sum(counts.values()),
        "actual_birth_EE_squares": birth_squares,
        "actual_positive_NE_squares": ne_squares,
        "actual_squares_by_kind": counts,
        "actual_nonzero_changes_by_cap_and_kind": changes,
        "path_area_cells_area_and_partition_inverse_checked": True,
        "cap0_internal_failure_square": internal,
        "cap1_last_failure_square": last,
        "cap2_only_cross_leakage_square": cross,
        "saturation_birth_orbit": birth_orbit,
        "same_core_different_global_order_cylinder": cylinder,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis():
    cap = cap_certificate()
    core = core_certificate()
    direct = direct_path_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-top-layer-saturation-round148-v1",
            "round": 148, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "age_stripped_Tj_core_cylinder_proved": True,
            "cap_family_transport_formulas_proved_arbitrary_order": True,
            "unique_stable_positive_overflow_symmetric_cap_proved": True,
            "saturation_is_round147_family_member_proved": True,
            "stable_calibration_remains_an_assumption_for_original_problem": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "state": "(i,j,a), i>=2, j>i, a>=0; n=j+a+1",
            "cap_rule": "k_c=min(i+j,n-c)=i+j-max(0,i-a+c-1)",
            "saturation": "k_sat=k_2=min(i+j,n-2)",
            "highest_stable_layer_clock": "n-2, determined by the stable window i+j<=n-2",
            "age_stripped_Tj_core": "pair (B(i,j),B(i+1,j)) with no S(a) suffix",
            "core_only_transport": "Tj jump is a function only of that age-stripped pair",
            "saturation_round147_parameters": "(omega0,omega1,omega2,alpha)=(3,2,1,1)",
        },
        "arbitrary_order_theorems": {
            "cap_correction_is_max_zero_i_minus_age_plus_cap_minus_1": True,
            "cap_Ti_jump_is_one_and_Ti_age_change_is_zero": True,
            "cap_Tj_jump_switches_from_zero_to_one_at_age_i_plus_cap": True,
            "cap_Tg_jump_switches_from_one_to_two_at_age_i_plus_cap": True,
            "cap_vertical_jump_is_one_iff_age_at_most_i_plus_cap_minus_2": True,
            "cap_Tj_age_change_is_one_exactly_at_age_i_plus_cap_minus_1": True,
            "stable_calibration_iff_cap_at_most_2": True,
            "positive_layers_iff_cap_at_most_3": True,
            "overflow_contained_symmetry_iff_cap_at_least_2": True,
            "cap2_is_unique_stable_positive_overflow_symmetric_cap": True,
            "cap2_has_unit_vertical_jump_exactly_on_overflow": True,
            "cap2_has_zero_spikes_and_only_cross_leakage": True,
            "cap2_belongs_to_round147_family_with_early_3_2_1_and_alpha_1": True,
            "core_only_transport_forces_full_Tj_age_invariance": True,
            "nontrivial_saturation_requires_global_order_not_merely_age_stripped_core": True,
            "actual_target_rule_follows": False,
        },
        "cap_certificate": cap,
        "core_certificate": core,
        "direct_path_certificate": direct,
        "summary": {
            "formula_cap_parameters": len(CAP_PARAMETERS),
            "formula_cap_state_checks": cap["cap_state_and_min_formula_checks"],
            "formula_cap_Tj_squares": cap["cap_Tj_squares_checked"],
            "formula_saturation_states": cap["saturation_states_checked"],
            "formula_saturation_cross_changes": cap[
                "nonzero_Tj_changes_by_cap_and_kind"]["2"]["cross"],
            "formula_age_stripped_Tj_cores": core["age_stripped_Tj_cores_checked"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_actual_complete_Tj_squares": direct["actual_complete_Tj_squares_checked"],
            "direct_saturation_cross_changes": direct[
                "actual_nonzero_changes_by_cap_and_kind"]["2"]["cross"],
            "saved_target_read": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "saturation_is_a_target_free_geometric_candidate_not_a_proven_natural_partner": True,
            "global_stable_ceiling_is_not_a_saved_target_coefficient": True,
            "stable_calibration_is_not_promoted_to_an_actual_target_theorem": True,
            "core_obstruction_does_not_exclude_suffix_or_global_order_sensitive_geometry": True,
            "saturation_remains_in_round144_affine_class_and_does_not_escape_old_obstruction": True,
            "no_saved_target_viability_or_residual_match_claim": True,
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
