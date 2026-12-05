#!/usr/bin/env python3
"""Standard-library independent replay of the round-151 north-count witness.

No project module or saved-target file is read.  Actual path words, area cells,
root-filter partitions and their inverse, the additive suffix alphabet, collapsed
layers, concentrated vertical transport and representative squares are rebuilt
independently and compared field by field and byte for byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区后缀北步计数.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
DIRECT_SQUARE_MAX_ORDER = 11
KINDS = ("interior", "last", "cross", "stable")
MOTIONS = ("T_i", "T_j", "T_g")


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def validate_age(age):
    require(type(age) is int and age >= 0, age)


def validate_state(i, j, age):
    require(type(i) is int and type(j) is int and type(age) is int and
            i >= 2 and j > i and age >= 0, (i, j, age))


def anchor(age):
    validate_age(age)
    return max(2, age)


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


def suffix_text(age):
    validate_age(age)
    return "" if age == 0 else "EE" + "NE" * (age - 1)


def count_c(age):
    validate_age(age)
    return (age - 1) if age >= 1 else 0


def unit_c(age):
    return int("N" in suffix_text(age))


def base_omega(age, c):
    return anchor(age) - age + 1 + c(age)


def count_omega(age):
    return base_omega(age, count_c)


def controlled_correction(i, j, age, c):
    validate_state(i, j, age)
    return 0 if age > i else i - age + 1 + c(age)


def count_correction(i, j, age):
    return controlled_correction(i, j, age, count_c)


def collapsed_correction(i, j, age):
    validate_state(i, j, age)
    if age > i:
        return 0
    return i + 1 if age == 0 else i


def controlled_layer(i, j, age, c):
    return i + j - controlled_correction(i, j, age, c)


def count_layer(i, j, age):
    return controlled_layer(i, j, age, count_c)


def unit_layer(i, j, age):
    return controlled_layer(i, j, age, unit_c)


def collapsed_layer(i, j, age):
    validate_state(i, j, age)
    if age > i:
        return i + j
    return j - 1 if age == 0 else j


def envelope_correction(i, j, age, c):
    validate_state(i, j, age)
    if age > i:
        return 0
    return max(base_omega(age, c) + i - anchor(age), max(0, i - age + 1))


def envelope_layer(i, j, age, c):
    return i + j - envelope_correction(i, j, age, c)


def generic_vertical(i, j, age, c):
    validate_state(i, j, age)
    if age > i:
        return 0
    if age == i:
        require(age >= 2, (i, j, age))
        return 1 + c(age)
    return 1 + c(age) - c(age + 1)


def concentrated_vertical(i, j, age):
    validate_state(i, j, age)
    if age == 0:
        return 1
    if age == i:
        require(age >= 2, (i, j, age))
        return age
    return 0


def generic_horizontal(motion, i, j, age, c):
    validate_state(i, j, age)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        kind = tj_square_kind(i, j, age)
        return {"interior": 0, "last": 0,
                "cross": -c(age), "stable": 1}[kind]
    require(motion == "T_g", motion)
    if age <= i:
        return 1
    if age == i + 1:
        return 1 - c(age)
    return 2


def closed_horizontal(motion, i, j, age):
    validate_state(i, j, age)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        return {"interior": 0, "last": 0,
                "cross": 1 - age, "stable": 1}[tj_square_kind(i, j, age)]
    require(motion == "T_g", motion)
    if age <= i:
        return 1
    if age == i + 1:
        return 2 - age
    return 2


def generic_change(i, j, age, c):
    kind = tj_square_kind(i, j, age)
    return {"interior": 0, "last": -c(age + 1),
            "cross": 1 + c(age), "stable": 0}[kind]


def closed_change(i, j, age):
    return {"interior": 0, "last": -age,
            "cross": age, "stable": 0}[tj_square_kind(i, j, age)]


def unit_contrast(i, j, age):
    validate_state(i, j, age)
    return 2 - age if 2 <= age <= i else 0


def birth_word(i, j):
    validate_state(i, j, 0)
    prefix = "NNENEN" if i == 2 else "NNENEEN" + "EN" * (i - 3) + "N"
    gap = j - i - 1
    return prefix + ("EN" if gap == 0 else "EEN" + "EN" * (gap - 1) + "N")


def shallow_word(i, j, age):
    validate_state(i, j, age)
    return birth_word(i, j) + suffix_text(age)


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


def plain_counts(values):
    return {str(key): values[key] for key in sorted(values)}


def expected_formula_counts():
    vertical = Counter({0: 30072, 1: 1653})
    vertical.update({age: 59 - 2 * age for age in range(2, 30)})
    tj = Counter({0: 17374, 1: 12753})
    tj.update({1 - age: 59 - 2 * age for age in range(3, 30)})
    tg = Counter({1: 18271, 2: 13482})
    tg.update({2 - age: 60 - 2 * age for age in range(3, 30)})
    changes = {
        "interior": Counter({0: 16618}),
        "last": Counter({-age: 58 - 2 * age for age in range(2, 29)}),
        "cross": Counter({age: 59 - 2 * age for age in range(3, 30)}),
        "stable": Counter({0: 12753}),
    }
    return vertical, tj, tg, changes


def formula_certificate():
    states = overflow_states = stable_states = support_states = 0
    overflow_north_excess_sum = unit_differing_states = 0
    envelope_checks = stable_checks = vertical_checks = 0
    ti_checks = tj_checks = tg_checks = 0
    vertical_counts, tj_jump_counts, tg_jump_counts = Counter(), Counter(), Counter()
    changes = {kind: Counter() for kind in KINDS}
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                states += 1
                overflow_states += age <= i
                stable_states += age > i
                north_count = suffix_text(age).count("N")
                activated = age <= i and north_count > 0
                support_states += activated
                overflow_north_excess_sum += north_count if age <= i else 0
                require(north_count == count_c(age) and activated == (2 <= age <= i),
                        (state, "count support"))
                value = count_layer(*state)
                require(value == collapsed_layer(*state) ==
                        envelope_layer(i, j, age, count_c) >= 1 and
                        count_correction(*state) == collapsed_correction(*state) ==
                        envelope_correction(i, j, age, count_c),
                        (state, "collapsed envelope"))
                require(value - unit_layer(*state) == unit_contrast(*state),
                        (state, "unit contrast"))
                unit_differing_states += value != unit_layer(*state)
                envelope_checks += 1
                if age > i:
                    require((value, count_correction(*state)) == (i + j, 0),
                            (state, "stable"))
                    stable_checks += 1
                observed = vertical_jump(count_layer, state)
                expected = generic_vertical(i, j, age, count_c)
                require(observed == expected == concentrated_vertical(i, j, age),
                        (state, observed, expected))
                vertical_counts[observed] += 1
                vertical_checks += 1
                require(horizontal_jump(count_layer, "T_i", state) ==
                        generic_horizontal("T_i", i, j, age, count_c) ==
                        closed_horizontal("T_i", i, j, age) == 1 and
                        age_change(count_layer, "T_i", state) == 0, (state, "Ti"))
                ti_checks += 1
                observed_tg = horizontal_jump(count_layer, "T_g", state)
                require(observed_tg == generic_horizontal("T_g", i, j, age, count_c) ==
                        closed_horizontal("T_g", i, j, age), (state, "Tg"))
                tg_jump_counts[observed_tg] += 1
                tg_checks += 1
                if j >= i + 2:
                    kind = tj_square_kind(i, j, age)
                    observed_tj = horizontal_jump(count_layer, "T_j", state)
                    change = age_change(count_layer, "T_j", state)
                    require(observed_tj == generic_horizontal("T_j", i, j, age, count_c) ==
                            closed_horizontal("T_j", i, j, age) and
                            change == generic_change(i, j, age, count_c) ==
                            closed_change(i, j, age) and
                            age_change(count_layer, "T_g", state) == change,
                            (state, "Tj"))
                    tj_jump_counts[observed_tj] += 1
                    changes[kind][change] += 1
                    tj_checks += 1
    require((states, overflow_states, stable_states, support_states) ==
            (32509, 18271, 14238, 15022), "state census")
    require((overflow_north_excess_sum, unit_differing_states) == (113680, 13482),
            "excess and unit contrast census")
    require((envelope_checks, stable_checks, vertical_checks, ti_checks,
             tj_checks, tg_checks) == (32509, 14238, 32509, 32509, 30856, 32509),
            "edge census")
    expected_v, expected_tj, expected_tg, expected_changes = expected_formula_counts()
    require(vertical_counts == expected_v, vertical_counts)
    require(tj_jump_counts == expected_tj, tj_jump_counts)
    require(tg_jump_counts == expected_tg, tg_jump_counts)
    require(changes == expected_changes, changes)
    nonaffine_triples = []
    for age in range(2, 29):
        j = age + 3
        triple = [generic_vertical(i, j, age, count_c)
                  for i in (age, age + 1, age + 2)]
        observed = [vertical_jump(count_layer, (i, j, age))
                    for i in (age, age + 1, age + 2)]
        pairs = [[count_layer(i, j, age), count_layer(i, j, age + 1)]
                 for i in (age, age + 1, age + 2)]
        require(triple == observed == [age, 0, 0] and
                triple[0] - 2 * triple[1] + triple[2] == age and
                pairs == [[j, j + age], [j, j], [j, j]], (age, triple, pairs))
        nonaffine_triples.append({"age": age, "j": j, "vertical_jumps": triple,
                                  "layers_before_after": pairs})
    require([count_omega(age) for age in range(8)] == [3, 2, 2, 3, 4, 5, 6, 7],
            "omega sequence")
    for age in range(61):
        require(count_c(age) <= anchor(age) + age - 1, (age, "positivity"))
    require([age <= 1 or count_c(age + 1) == 0 for age in range(9)] ==
            [True, True, False, False, False, False, False, False, False],
            "affine ages")
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "states": states, "overflow_states": overflow_states,
        "stable_states": stable_states,
        "north_activated_support_states": support_states,
        "overflow_north_excess_sum": overflow_north_excess_sum,
        "unit_activation_differing_states": unit_differing_states,
        "envelope_layer_checks": envelope_checks,
        "stable_calibration_checks": stable_checks,
        "vertical_edges_checked": vertical_checks, "Ti_edges_checked": ti_checks,
        "Tj_squares_checked": tj_checks, "Tg_squares_checked": tg_checks,
        "vertical_jump_counts": plain_counts(vertical_counts),
        "Tj_jump_counts": plain_counts(tj_jump_counts),
        "Tg_jump_counts": plain_counts(tg_jump_counts),
        "Tj_age_changes_by_kind": {kind: plain_counts(value) for kind, value in changes.items()},
        "north_count_nonaffine_triples": nonaffine_triples,
        "round146_omega_ages_0_through_7": [count_omega(age) for age in range(8)],
        "saved_target_read": False,
    }


def direct_path_certificate():
    paths, support_paths, overflow_north_excess_sum = {}, 0, 0
    vertical_counts = Counter()
    for n in range(3, DIRECT_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                word = shallow_word(i, j, age)
                suffix = suffix_text(age)
                north_count = suffix.count("N")
                target = expected_pair_partition(n, i, j)
                activated = age <= i and north_count > 0
                cells = path_cells(word)
                require(order(state) == n and len(word) == 2 * n and len(cells) == 4 and
                        cells == pair_cells(i, j) and word == birth_word(i, j) + suffix and
                        path_from_partition(n, target) == word and
                        root_filter_partition(n, word) == target and
                        north_count == count_c(age) and activated == (2 <= age <= i) and
                        count_layer(*state) == collapsed_layer(*state) ==
                        envelope_layer(i, j, age, count_c) >= 1, (state, word))
                paths[state] = {"path_word": word, "suffix": suffix,
                                "suffix_north_count": north_count,
                                "overflow": age <= i, "activated": activated,
                                "overflow_north_excess": north_count if age <= i else 0}
                support_paths += activated
                overflow_north_excess_sum += north_count if age <= i else 0
                vertical_counts[vertical_jump(count_layer, state)] += 1
    require((len(paths), support_paths, overflow_north_excess_sum) == (165, 50, 80),
            "actual path census")
    require(vertical_counts == Counter({0: 104, 1: 45, 2: 7, 3: 5, 4: 3, 5: 1}),
            vertical_counts)
    counts = {kind: 0 for kind in KINDS}
    changes = {kind: Counter() for kind in KINDS}
    birth_squares = ne_squares = 0
    for n in range(3, DIRECT_SQUARE_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 2, n):
                age = n - j - 1
                p, h, u, end = ((i, j, age), (i + 1, j, age),
                                (i, j, age + 1), (i + 1, j, age + 1))
                require(all(state in paths for state in (p, h, u, end)), (p, h, u, end))
                wp, wh, wu, we = (paths[state]["path_word"] for state in (p, h, u, end))
                extension = "EE" if age == 0 else "NE"
                birth_squares += age == 0
                ne_squares += age >= 1
                require(wu == wp + extension and we == wh + extension, (p, "suffix square"))
                kind = tj_square_kind(*p)
                before = count_layer(*h) - count_layer(*p)
                after = count_layer(*end) - count_layer(*u)
                change = after - before
                require(change == closed_change(*p), (p, change))
                counts[kind] += 1
                changes[kind][change] += 1
    require(counts == {"interior": 62, "last": 9, "cross": 6, "stable": 7} and
            (birth_squares, ne_squares) == (28, 56), counts)
    require(changes == {"interior": Counter({0: 62}),
                        "last": Counter({-4: 1, -3: 3, -2: 5}),
                        "cross": Counter({3: 4, 4: 2}),
                        "stable": Counter({0: 7})}, changes)

    def path_record(state):
        item = paths[state]
        return {"state": list(state), "order": order(state), "word": item["path_word"],
                "suffix": item["suffix"], "suffix_north_count": item["suffix_north_count"],
                "overflow": item["overflow"], "activated": item["activated"],
                "overflow_north_excess": item["overflow_north_excess"]}

    vertical_triple = []
    for i in range(2, 5):
        source, target = (i, 6, 2), (i, 6, 3)
        before, after = count_layer(*source), count_layer(*target)
        vertical_triple.append({"source": path_record(source), "target": path_record(target),
                                "layers_before_after": [before, after],
                                "vertical_jump": after - before})
    require([item["vertical_jump"] for item in vertical_triple] == [2, 0, 0] and
            [item["layers_before_after"] for item in vertical_triple] ==
            [[6, 8], [6, 6], [6, 6]], vertical_triple)

    def square_record(state):
        i, j, age = state
        states = [(i, j, age), (i + 1, j, age),
                  (i, j, age + 1), (i + 1, j, age + 1)]
        layers = [count_layer(*item) for item in states]
        unit_layers = [unit_layer(*item) for item in states]
        return {"kind": tj_square_kind(*state),
                "paths_P_H_UP_UH": [path_record(item) for item in states],
                "layers_P_H_UP_UH": layers,
                "round150_unit_layers_P_H_UP_UH": unit_layers,
                "Tj_jump_before_after_U": [layers[1] - layers[0], layers[3] - layers[2]],
                "Tj_age_change": layers[3] - layers[2] - layers[1] + layers[0]}

    interior, last, cross = (square_record((2, 4, 1)), square_record((2, 4, 2)),
                             square_record((2, 4, 3)))
    require(interior["layers_P_H_UP_UH"] == [4, 4, 4, 4] and
            interior["round150_unit_layers_P_H_UP_UH"] == [4, 4, 4, 4] and
            interior["Tj_age_change"] == 0, interior)
    require(last["layers_P_H_UP_UH"] == [4, 4, 6, 4] and
            last["round150_unit_layers_P_H_UP_UH"] == [4, 4, 6, 5] and
            last["Tj_age_change"] == -2, last)
    require(cross["layers_P_H_UP_UH"] == [6, 4, 6, 7] and
            cross["round150_unit_layers_P_H_UP_UH"] == [6, 5, 6, 7] and
            cross["Tj_age_change"] == 3, cross)
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "square_source_orders": [3, DIRECT_SQUARE_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_north_activated_paths": support_paths,
        "actual_overflow_north_excess_sum": overflow_north_excess_sum,
        "actual_vertical_jump_counts": plain_counts(vertical_counts),
        "actual_complete_Tj_squares_checked": sum(counts.values()),
        "actual_birth_EE_squares": birth_squares,
        "actual_positive_NE_squares": ne_squares,
        "actual_squares_by_kind": counts,
        "actual_Tj_age_changes_by_kind": {kind: plain_counts(value) for kind, value in changes.items()},
        "path_word_suffix_area_cells_and_partition_inverse_checked": True,
        "north_count_nonaffine_vertical_actual_path_triple": vertical_triple,
        "north_count_interior_invariant_square": interior,
        "north_count_last_overflow_failure_square": last,
        "north_count_cross_change_three_square": cross,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis():
    formula = formula_certificate()
    direct = direct_path_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-suffix-north-count-round151-v1",
            "round": 151, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "north_count_amplitude_defined_by_actual_suffix_geometry": True,
            "north_count_amplitude_unique_or_target_forced": False,
            "round150_unit_activation_is_not_the_additive_north_count": True,
            "positive_overflow_correction_is_i_and_layer_is_j": True,
            "all_positive_age_interior_NE_jumps_vanish": True,
            "last_overflow_jump_at_age_a_is_a": True,
            "north_count_rule_inside_round146_fixed_age_affine_class": True,
            "north_count_rule_outside_round144_longitudinal_affine_class": True,
            "north_count_rule_preserves_all_interior_Tj_age_invariance": True,
            "north_count_rule_fails_last_overflow_and_cross_symmetry": True,
            "round149_symmetric_collapse_hypotheses_hold_for_count_rule": False,
            "old_round144_order9_obstruction_covers_count_rule": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "state": "(i,j,a), i>=2, j>i, a>=0; n=j+a+1",
            "suffix": "S(0) empty; S(a)=EE(NE)^(a-1) for a>=1",
            "north_count_amplitude": "c#(a)=#_N(S(a))=(a-1)_+",
            "collapsed_correction": "i+1 at age zero overflow; i at positive-age overflow; zero stable",
            "collapsed_layer": "j-1 at age zero; j at positive-age overflow; i+j stable",
            "round146_parameters": "alpha(a)=1; omega=(3,2,2,3,4,5,...)",
            "vertical_concentration": "V(0)=1; V(a,i)=a on i=a>=2 and zero otherwise",
            "unit_activation_contrast": "k_count-k_unit=2-a for 2<=a<=i and zero otherwise",
        },
        "arbitrary_order_theorems": {
            "suffix_north_count_is_age_minus_1_positive_part": True,
            "count_rule_is_positive_stable_calibrated_and_Ti_unit": True,
            "positive_age_overflow_correction_is_i_and_layer_is_j": True,
            "all_positive_age_interior_NE_jumps_vanish": True,
            "last_overflow_jump_is_a_and_each_age_gives_a_0_0": True,
            "count_rule_is_inside_round146_but_outside_round144": True,
            "Tj_jumps_are_0_0_1_minus_a_1_in_the_four_regions": True,
            "Tg_jumps_are_1_1_2_minus_a_2_in_the_four_regions": True,
            "Tj_age_changes_are_0_minus_a_a_0_in_the_four_regions": True,
            "interior_symmetry_survives_but_last_and_cross_symmetry_fail": True,
            "additive_count_does_not_identify_actual_target_rule": False,
        },
        "formula_certificate": formula,
        "direct_path_certificate": direct,
        "summary": {
            "formula_states": formula["states"],
            "formula_north_activated_support_states": formula["north_activated_support_states"],
            "formula_overflow_north_excess_sum": formula["overflow_north_excess_sum"],
            "formula_unit_activation_differing_states": formula["unit_activation_differing_states"],
            "formula_nonaffine_age_triples": len(formula["north_count_nonaffine_triples"]),
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_north_activated_paths": direct["actual_north_activated_paths"],
            "direct_actual_complete_Tj_squares": direct["actual_complete_Tj_squares_checked"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "unit_N_weight_is_an_additive_path_statistic_not_a_target_fit": True,
            "additive_count_is_not_claimed_to_be_the_unique_natural_amplitude": True,
            "round150_unit_activation_and_round151_count_are_different_rules": True,
            "last_overflow_stable_truncation_remains_the_nonaffine_mechanism": True,
            "old_order9_obstruction_is_not_rerun_and_does_not_cover_this_nonmember": True,
            "stable_calibration_remains_an_assumption_for_original_problem": True,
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
    raw = path.read_bytes()
    loaded = json.loads(raw)
    rebuilt = build_analysis()
    require(loaded == rebuilt, "field-by-field witness mismatch")
    require(raw == serialized(rebuilt), "byte-for-byte witness mismatch")
    digest = hashlib.sha256(raw).hexdigest()
    if args.sha256:
        require(digest == args.sha256, (digest, args.sha256))
    print(json.dumps({"verified": str(path), "bytes": len(raw), "sha256": digest,
                      "summary": rebuilt["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
