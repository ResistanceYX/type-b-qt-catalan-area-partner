#!/usr/bin/env python3
"""Standard-library independent replay of the round-149 envelope witness.

No project module or saved-target file is read.  The path/root-filter bijection,
base and envelope corrections, all transport formulas, actual path records and
both explicit infinite rules are rebuilt independently and compared byte for byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区非仿射饱和包络.json"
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


def zero(age):
    validate_age(age)
    return 0


def spike_omega(age):
    validate_age(age)
    return 0 if age <= 1 else 2 if age == 2 else 1


def general_omega(age):
    validate_age(age)
    return age * age - 3 * age + 1


def general_alpha(age):
    validate_age(age)
    return (-1) ** age * (2 * age - 1)


def base_correction(i, j, age, omega, alpha):
    validate_state(i, j, age)
    if age > i:
        return 0
    r = anchor(age)
    require(i >= r, (i, j, age, r))
    return omega(age) + alpha(age) * (i - r)


def base_layer(i, j, age, omega, alpha):
    return i + j - base_correction(i, j, age, omega, alpha)


def clock(i, j, age):
    validate_state(i, j, age)
    return max(0, i - age + 1)


def excess(i, j, age, omega, alpha):
    return max(0, base_correction(i, j, age, omega, alpha) - clock(i, j, age))


def envelope_correction(i, j, age, omega, alpha):
    return clock(i, j, age) + excess(i, j, age, omega, alpha)


def envelope_layer(i, j, age, omega, alpha):
    return i + j - envelope_correction(i, j, age, omega, alpha)


def absorption_criterion(age, omega, alpha):
    r = anchor(age)
    return alpha(age) <= 1 and omega(age) <= r - age + 1


def generic_vertical_formula(i, j, age, omega, alpha):
    if age > i:
        return 0
    following = 0 if age == i else excess(i, j, age + 1, omega, alpha)
    return 1 + excess(i, j, age, omega, alpha) - following


def generic_horizontal_formula(motion, i, j, age, omega, alpha):
    validate_state(i, j, age)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        require(j >= i + 2, (i, j, age))
    end = horizontal(motion, (i, j, age))
    naive = 2 if motion == "T_g" else 1
    return naive - (envelope_correction(*end, omega, alpha) -
                    envelope_correction(i, j, age, omega, alpha))


def generic_tj_age_change(i, j, age, omega, alpha):
    kind = tj_square_kind(i, j, age)

    def F(x, a):
        return excess(x, j, a, omega, alpha)

    if kind == "interior":
        return F(i + 1, age) - F(i, age) - F(i + 1, age + 1) + F(i, age + 1)
    if kind == "last":
        return F(i + 1, age) - F(i, age) - F(i + 1, age + 1)
    if kind == "cross":
        return 1 + F(i + 1, age)
    return 0


def spike_excess(i, j, age):
    validate_state(i, j, age)
    return int((i, age) == (2, 2))


def spike_composite_correction(i, j, age):
    return clock(i, j, age) + spike_excess(i, j, age)


def spike_composite_layer(i, j, age):
    validate_state(i, j, age)
    return i + j - spike_composite_correction(i, j, age)


def spike_vertical_formula(i, j, age):
    validate_state(i, j, age)
    if age > i:
        return 0
    if (i, age) == (2, 1):
        return 0
    if (i, age) == (2, 2):
        return 2
    return 1


def spike_tj_age_change_formula(i, j, age):
    kind = tj_square_kind(i, j, age)
    if kind == "interior" and (i, age) == (2, 1):
        return 1
    if kind == "last" and (i, age) == (2, 2):
        return -1
    if kind == "cross":
        return 1
    return 0


def delayed_delay(age):
    validate_age(age)
    return max(0, 4 - age)


def delayed_omega(age):
    validate_age(age)
    return {0: 2, 1: 1, 2: 0, 3: 1}.get(age, 2)


def delayed_alpha(age):
    validate_age(age)
    return 2


def delayed_base_layer(i, j, age):
    return base_layer(i, j, age, delayed_omega, delayed_alpha)


def delayed_composite_correction(i, j, age):
    d = clock(i, j, age)
    return d + max(0, d - delayed_delay(age))


def delayed_composite_layer(i, j, age):
    validate_state(i, j, age)
    return i + j - delayed_composite_correction(i, j, age)


def delayed_C(age):
    validate_age(age)
    return int(age >= 4)


def delayed_u(age):
    validate_age(age)
    require(age >= 1, age)
    return 1 if age <= 3 else 2


def delayed_vertical_formula(i, j, age):
    validate_state(i, j, age)
    if age > i:
        return 0
    return 1 if age <= 3 else 2


def delayed_tj_age_change_formula(i, j, age):
    kind = tj_square_kind(i, j, age)
    if kind == "cross":
        return 1 if age == 3 else 2
    return 0


def uniform_correction(i, j, age):
    validate_state(i, j, age)
    return max(0, i - anchor(age) - age)


def uniform_base_layer(i, j, age):
    return i + j - uniform_correction(i, j, age)


def plain_counts(values):
    return {str(key): values[key] for key in sorted(values)}


def formula_certificate():
    states = overflow_states = stable_states = 0
    vertical_checks = ti_checks = tj_checks = tg_checks = 0
    base_positivity = min_identity = stable_checks = absorption_checks = 0
    delayed_affine_identities = 0
    vertical_counts = {"spike": Counter(), "delayed": Counter()}
    tj_jump_counts = {"spike": Counter(), "delayed": Counter()}
    tg_jump_counts = {"spike": Counter(), "delayed": Counter()}
    changes = {name: {kind: Counter() for kind in KINDS}
               for name in ("spike", "delayed")}
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                states += 1
                overflow_states += age <= i
                stable_states += age > i
                d = clock(i, j, age)
                saturated_layer = i + j - d
                require(uniform_correction(i, j, age) <= d and
                        min(uniform_base_layer(*state), j + age - 1) == saturated_layer,
                        (state, "uniform absorption"))
                absorption_checks += 1
                specifications = (
                    ("spike", spike_omega, zero,
                     lambda x, y, a: base_layer(x, y, a, spike_omega, zero),
                     spike_composite_layer, spike_composite_correction,
                     spike_vertical_formula, spike_tj_age_change_formula),
                    ("delayed", delayed_omega, delayed_alpha, delayed_base_layer,
                     delayed_composite_layer, delayed_composite_correction,
                     delayed_vertical_formula, delayed_tj_age_change_formula),
                )
                for (name, omega, alpha, original, composite, correction,
                     vertical_formula, change_formula) in specifications:
                    old = original(*state)
                    value = composite(*state)
                    require(old >= 1, (name, state, old))
                    base_positivity += 1
                    require(value == min(old, j + age - 1) ==
                            envelope_layer(i, j, age, omega, alpha) ==
                            i + j - correction(*state) >= 1,
                            (name, state, old, value))
                    min_identity += 1
                    require(correction(*state) ==
                            envelope_correction(i, j, age, omega, alpha),
                            (name, state, "generic envelope"))
                    if age > i:
                        require(value == i + j and correction(*state) == 0,
                                (name, state, "stable calibration"))
                        stable_checks += 1
                    rule = lambda x, y, a, fun=composite: fun(x, y, a)
                    observed_vertical = vertical_jump(rule, state)
                    expected_vertical = vertical_formula(i, j, age)
                    require(observed_vertical == expected_vertical ==
                            generic_vertical_formula(i, j, age, omega, alpha),
                            (name, state, observed_vertical, expected_vertical))
                    vertical_counts[name][observed_vertical] += 1
                    vertical_checks += 1
                    observed_ti = horizontal_jump(rule, "T_i", state)
                    require(observed_ti == generic_horizontal_formula(
                        "T_i", i, j, age, omega, alpha) == 1 and
                        age_change(rule, "T_i", state) == 0,
                        (name, state, observed_ti))
                    ti_checks += 1
                    observed_tg = horizontal_jump(rule, "T_g", state)
                    expected_tg = generic_horizontal_formula(
                        "T_g", i, j, age, omega, alpha)
                    expected_tg_change = (generic_horizontal_formula(
                        "T_g", i, j, age + 1, omega, alpha) - expected_tg)
                    require(observed_tg == expected_tg and
                            age_change(rule, "T_g", state) == expected_tg_change,
                            (name, state, "Tg"))
                    tg_jump_counts[name][observed_tg] += 1
                    tg_checks += 1
                    if j >= i + 2:
                        kind = tj_square_kind(i, j, age)
                        observed_tj = horizontal_jump(rule, "T_j", state)
                        change = age_change(rule, "T_j", state)
                        expected_change = change_formula(i, j, age)
                        require(observed_tj == generic_horizontal_formula(
                            "T_j", i, j, age, omega, alpha) and
                            change == expected_change ==
                            generic_tj_age_change(i, j, age, omega, alpha),
                            (name, state, observed_tj, change, expected_change))
                        require(age_change(rule, "T_g", state) == change,
                                (name, state, "Tg/Tj change"))
                        tj_jump_counts[name][observed_tj] += 1
                        changes[name][kind][change] += 1
                        tj_checks += 1
                if 1 <= age <= i:
                    expected_h = sum(delayed_u(ell) for ell in range(age, i + 1))
                    require(delayed_composite_correction(i, j, age) == expected_h,
                            (state, expected_h))
                    delayed_affine_identities += 1
    require((states, overflow_states, stable_states) == (32509, 18271, 14238), states)
    require((base_positivity, min_identity, stable_checks, absorption_checks) ==
            (65018, 65018, 28476, 32509), "state totals")
    require((vertical_checks, ti_checks, tj_checks, tg_checks) ==
            (65018, 65018, 61712, 65018), "edge totals")
    require(delayed_affine_identities == 16618, delayed_affine_identities)
    require(vertical_counts["spike"] == Counter({0: 14294, 1: 18160, 2: 55}) and
            vertical_counts["delayed"] == Counter({0: 14238, 1: 6220, 2: 12051}),
            vertical_counts)
    require(tj_jump_counts["spike"] == Counter({0: 18049, 1: 12807}) and
            tj_jump_counts["delayed"] == Counter({-1: 17885, 0: 218, 1: 12753}),
            tj_jump_counts)
    require(tg_jump_counts["spike"] == Counter({1: 18972, 2: 13537}) and
            tg_jump_counts["delayed"] == Counter({0: 18805, 1: 222, 2: 13482}),
            tg_jump_counts)
    require(changes["spike"] == {
        "interior": Counter({0: 16563, 1: 55}),
        "last": Counter({0: 702, -1: 54}),
        "cross": Counter({1: 729}), "stable": Counter({0: 12753})}, changes["spike"])
    require(changes["delayed"] == {
        "interior": Counter({0: 16618}), "last": Counter({0: 756}),
        "cross": Counter({1: 53, 2: 676}), "stable": Counter({0: 12753})},
        changes["delayed"])
    absorption_ages = 0
    for age in range(FORMULA_MAX_ORDER + 1):
        r = anchor(age)
        for omega, alpha in ((general_omega, general_alpha),
                             (spike_omega, zero), (delayed_omega, delayed_alpha)):
            criterion = absorption_criterion(age, omega, alpha)
            initial = omega(age) - (r - age + 1)
            slope = alpha(age) - 1
            require(criterion == (initial <= 0 and slope <= 0),
                    (age, omega(age), alpha(age), criterion))
            absorption_ages += 1
    require(absorption_ages == 183, absorption_ages)
    require([delayed_C(age) for age in range(9)] == [0, 0, 0, 0, 1, 1, 1, 1, 1],
            "delayed C")
    require([delayed_composite_correction(i, 8, 2) for i in range(2, 7)] ==
            [1, 2, 4, 6, 8], "horizontal kink")
    require([delayed_base_layer(i, 6, 2) for i in range(2, 5)] == [8, 7, 6] and
            [delayed_composite_layer(i, 6, 2) for i in range(2, 5)] == [7, 7, 6],
            "strict horizontal kink")
    require([vertical_jump(spike_composite_layer, (i, 6, 1))
             for i in range(2, 5)] == [0, 1, 1], "non-affine vertical triple")
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "states_per_rule": states, "overflow_states_per_rule": overflow_states,
        "stable_states_per_rule": stable_states,
        "base_positivity_checks": base_positivity,
        "min_envelope_identity_checks": min_identity,
        "stable_calibration_checks": stable_checks,
        "round138_uniform_absorption_checks": absorption_checks,
        "vertical_edges_checked": vertical_checks, "Ti_edges_checked": ti_checks,
        "Tj_squares_checked": tj_checks, "Tg_squares_checked": tg_checks,
        "vertical_jump_counts": {name: plain_counts(value)
                                 for name, value in vertical_counts.items()},
        "Tj_jump_counts": {name: plain_counts(value)
                           for name, value in tj_jump_counts.items()},
        "Tg_jump_counts": {name: plain_counts(value)
                           for name, value in tg_jump_counts.items()},
        "Tj_age_changes_by_rule_and_kind": {
            name: {kind: plain_counts(value) for kind, value in regions.items()}
            for name, regions in changes.items()},
        "absorption_affine_boundary_checks": absorption_ages,
        "delayed_positive_age_affine_identities": delayed_affine_identities,
        "delayed_C_ages_0_through_8": [delayed_C(age) for age in range(9)],
        "spike_vertical_nonaffine_triple": [0, 1, 1],
        "delayed_horizontal_kink_layers": [7, 7, 6],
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
                        spike_composite_layer(*state) ==
                        min(base_layer(i, j, age, spike_omega, zero), j + age - 1) and
                        delayed_composite_layer(*state) ==
                        min(delayed_base_layer(*state), j + age - 1),
                        (state, word, target))
                paths[state] = word
    require(len(paths) == 165, len(paths))
    counts = {kind: 0 for kind in KINDS}
    changes = {name: {kind: Counter() for kind in KINDS}
               for name in ("spike", "delayed")}
    birth_squares = ne_squares = 0
    for n in range(3, DIRECT_SQUARE_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 2, n):
                age = n - j - 1
                p, h, u, end = ((i, j, age), (i + 1, j, age),
                                (i, j, age + 1), (i + 1, j, age + 1))
                require(all(state in paths for state in (p, h, u, end)),
                        (p, h, u, end))
                wp, wh, wu, we = (paths[state] for state in (p, h, u, end))
                suffix = "EE" if age == 0 else "NE"
                birth_squares += age == 0
                ne_squares += age >= 1
                require(wu == wp + suffix and we == wh + suffix and
                        wp == shallow_word(i, j, age) and
                        wh == shallow_word(i + 1, j, age), (p, "actual square"))
                kind = tj_square_kind(i, j, age)
                counts[kind] += 1
                for name, rule, formula in (
                        ("spike", spike_composite_layer, spike_tj_age_change_formula),
                        ("delayed", delayed_composite_layer,
                         delayed_tj_age_change_formula)):
                    change = ((rule(*end) - rule(*u)) - (rule(*h) - rule(*p)))
                    require(change == formula(i, j, age), (name, p, change))
                    changes[name][kind][change] += 1
    require(counts == {"interior": 62, "last": 9, "cross": 6, "stable": 7} and
            (birth_squares, ne_squares) == (28, 56), counts)
    require(changes["spike"] == {
        "interior": Counter({0: 56, 1: 6}), "last": Counter({0: 4, -1: 5}),
        "cross": Counter({1: 6}), "stable": Counter({0: 7})}, changes["spike"])
    require(changes["delayed"] == {
        "interior": Counter({0: 62}), "last": Counter({0: 9}),
        "cross": Counter({1: 4, 2: 2}), "stable": Counter({0: 7})},
        changes["delayed"])

    def path_record(state):
        return {"state": list(state), "order": order(state), "word": paths[state]}

    vertical_triple = []
    for i in range(2, 5):
        source, target = (i, 6, 1), (i, 6, 2)
        before, after = spike_composite_layer(*source), spike_composite_layer(*target)
        vertical_triple.append({
            "source": path_record(source), "target": path_record(target),
            "layers_before_after": [before, after], "vertical_jump": after - before})
    require([item["vertical_jump"] for item in vertical_triple] == [0, 1, 1],
            vertical_triple)
    horizontal_kink = []
    for i in range(2, 5):
        state = (i, 6, 2)
        horizontal_kink.append({
            **path_record(state), "base_layer": delayed_base_layer(*state),
            "composite_layer": delayed_composite_layer(*state),
            "composite_correction": delayed_composite_correction(*state)})
    require([item["base_layer"] for item in horizontal_kink] == [8, 7, 6] and
            [item["composite_layer"] for item in horizontal_kink] == [7, 7, 6] and
            [item["composite_correction"] for item in horizontal_kink] == [1, 2, 4],
            horizontal_kink)

    def square_record(state, rule):
        i, j, age = state
        states = [(i, j, age), (i + 1, j, age),
                  (i, j, age + 1), (i + 1, j, age + 1)]
        layers = [rule(*item) for item in states]
        return {"kind": tj_square_kind(i, j, age),
                "paths_P_H_UP_UH": [path_record(item) for item in states],
                "layers_P_H_UP_UH": layers,
                "Tj_jump_before_after_U": [layers[1] - layers[0],
                                             layers[3] - layers[2]],
                "Tj_age_change": layers[3] - layers[2] - layers[1] + layers[0]}

    spike_internal = square_record((2, 4, 1), spike_composite_layer)
    spike_last = square_record((2, 4, 2), spike_composite_layer)
    delayed_cross3 = square_record((2, 4, 3), delayed_composite_layer)
    delayed_cross4 = square_record((3, 5, 4), delayed_composite_layer)
    require(spike_internal["layers_P_H_UP_UH"] == [4, 4, 4, 5] and
            spike_internal["Tj_age_change"] == 1, spike_internal)
    require(spike_last["layers_P_H_UP_UH"] == [4, 5, 6, 6] and
            spike_last["Tj_age_change"] == -1, spike_last)
    require(delayed_cross3["layers_P_H_UP_UH"] == [6, 6, 6, 7] and
            delayed_cross3["Tj_age_change"] == 1, delayed_cross3)
    require(delayed_cross4["layers_P_H_UP_UH"] == [8, 7, 8, 9] and
            delayed_cross4["Tj_age_change"] == 2, delayed_cross4)
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "square_source_orders": [3, DIRECT_SQUARE_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_complete_Tj_squares_checked": sum(counts.values()),
        "actual_birth_EE_squares": birth_squares,
        "actual_positive_NE_squares": ne_squares,
        "actual_squares_by_kind": counts,
        "actual_Tj_age_changes_by_rule_and_kind": {
            name: {kind: plain_counts(value) for kind, value in regions.items()}
            for name, regions in changes.items()},
        "path_area_cells_area_and_partition_inverse_checked": True,
        "spike_nonaffine_vertical_actual_path_triple": vertical_triple,
        "spike_internal_failure_square": spike_internal,
        "spike_last_failure_square": spike_last,
        "delayed_horizontal_kink_actual_path_triple": horizontal_kink,
        "delayed_cross_age3_square": delayed_cross3,
        "delayed_cross_age4_square": delayed_cross4,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis():
    formula = formula_certificate()
    direct = direct_path_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-nonaffine-saturation-envelope-round149-v1",
            "round": 149, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "general_envelope_transport_proved_arbitrary_order": True,
            "absorption_criterion_proved_arbitrary_order": True,
            "symmetric_composite_vertical_affine_collapse_proved_arbitrary_order": True,
            "delayed_rule_strictly_outside_round146_fixed_age_affine_class": True,
            "delayed_rule_inside_round144_longitudinal_affine_class": True,
            "spike_composite_outside_round144_longitudinal_affine_class": True,
            "spike_composite_fails_overflow_contained_symmetry": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "state": "(i,j,a), i>=2, j>i, a>=0; n=j+a+1",
            "round146_base": "H=omega(a)+alpha(a)*(i-r(a)) on overflow; H=0 stable",
            "saturation_clock": "D=max(0,i-a+1); n-2=i+j-D",
            "composite": "k_hat=min(k,n-2)=i+j-max(H,D)",
            "excess": "F=max(0,H-D); k_hat=i+j-D-F",
            "basepoint_excess": "C(a)=F(a,r(a)), r(a)=max(2,a)",
            "overflow_contained_symmetry": "interior and last-overflow Tj squares age invariant",
            "spike_composite": "H_hat=D+1_{(i,a)=(2,2)}",
            "delayed_exceedance": "d(a)=max(0,4-a); H_hat=D+max(0,D-d(a))",
        },
        "arbitrary_order_theorems": {
            "positive_stable_Ti_preservation_for_positive_stable_unit_Ti_bases": True,
            "absorption_iff_alpha_at_most_1_and_omega_at_most_r_minus_age_plus_1": True,
            "vertical_jump_is_1_plus_F_current_minus_F_next_on_overflow": True,
            "interior_change_is_difference_of_F_increments": True,
            "last_change_is_old_F_increment_minus_next_basepoint_F": True,
            "cross_change_is_1_plus_basepoint_F_and_stable_change_is_zero": True,
            "symmetric_composite_vertical_jumps_are_constant_in_i": True,
            "symmetric_composite_belongs_to_round144_affine_update_class": True,
            "symmetric_composite_need_not_belong_to_round146_Ti_class": True,
            "cross_leakage_at_age_at_least3_equals_common_vertical_jump": True,
            "round138_uniform_nonaffine_base_is_fully_absorbed": True,
            "spike_composite_has_nonaffine_vertical_update_and_symmetry_failures": True,
            "delayed_composite_has_horizontal_kink_but_constant_vertical_updates": True,
            "old_round144_order9_obstruction_still_covers_every_symmetric_composite": True,
            "actual_target_rule_follows": False,
        },
        "formula_certificate": formula,
        "direct_path_certificate": direct,
        "summary": {
            "formula_states_per_rule": formula["states_per_rule"],
            "formula_two_rule_state_checks": formula["min_envelope_identity_checks"],
            "formula_two_rule_Tj_squares": formula["Tj_squares_checked"],
            "formula_round138_absorption_states": formula[
                "round138_uniform_absorption_checks"],
            "formula_delayed_positive_age_affine_identities": formula[
                "delayed_positive_age_affine_identities"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_actual_complete_Tj_squares": direct[
                "actual_complete_Tj_squares_checked"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "new_horizontal_kink_is_not_a_new_longitudinal_update_class": True,
            "non_symmetric_spike_escape_does_not_satisfy_the_requested_symmetry": True,
            "absorption_criterion_applies_to_round146_bases_not_every_path_rule": True,
            "round138_absorption_is_a_separate_direct_inequality": True,
            "old_order9_obstruction_is_cited_by_class_membership_not_rerun": True,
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
