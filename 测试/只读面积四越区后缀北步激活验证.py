#!/usr/bin/env python3
"""Standard-library independent replay of the round-150 suffix witness.

No project module or saved-target file is read.  The actual path words, area
cells, root-filter partition bijection, suffix alphabet, general positivity and
affine-membership checks, transport formulas, and representative squares are
rebuilt independently and compared field by field and byte for byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区后缀北步激活.json"
FORMULA_MAX_ORDER = 60
GENERIC_MAX_ORDER = 16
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


def c_value(c, age):
    validate_age(age)
    value = c(age)
    require(type(value) is int and value >= 0, (age, value))
    return value


def north_c(age):
    return int("N" in suffix_text(age))


def only_two_c(age):
    validate_age(age)
    return int(age == 2)


def only_three_c(age):
    validate_age(age)
    return int(age == 3)


def base_omega(age, c):
    return anchor(age) - age + 1 + c_value(c, age)


def north_omega(age):
    return base_omega(age, north_c)


def controlled_layer(i, j, age, c):
    validate_state(i, j, age)
    correction = 0 if age > i else i - age + 1 + c_value(c, age)
    return i + j - correction


def north_layer(i, j, age):
    return controlled_layer(i, j, age, north_c)


def saturated_layer(i, j, age):
    validate_state(i, j, age)
    return min(i + j, j + age - 1)


def north_direct_layer(i, j, age):
    return saturated_layer(i, j, age) - int(2 <= age <= i)


def envelope_layer(i, j, age, c):
    validate_state(i, j, age)
    if age > i:
        base = i + j
    else:
        base = i + j - (base_omega(age, c) + i - anchor(age))
    return min(base, j + age - 1)


def spike_round149_layer(i, j, age):
    return saturated_layer(i, j, age) - int((i, age) == (2, 2))


def positivity_bound(age):
    return anchor(age) + age - 1


def positive_at_age(age, c):
    return c_value(c, age) <= positivity_bound(age)


def affine_age(age, c):
    validate_age(age)
    return age <= 1 or c_value(c, age + 1) == 0


def vertical_formula(i, j, age, c):
    validate_state(i, j, age)
    if age > i:
        return 0
    if age == i:
        require(age >= 2, (i, j, age))
        return 1 + c_value(c, age)
    return 1 + c_value(c, age) - c_value(c, age + 1)


def horizontal_formula(motion, i, j, age, c):
    validate_state(i, j, age)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        kind = tj_square_kind(i, j, age)
        return {"interior": 0, "last": 0,
                "cross": -c_value(c, age), "stable": 1}[kind]
    require(motion == "T_g", motion)
    if age <= i:
        return 1
    if age == i + 1:
        return 1 - c_value(c, age)
    return 2


def change_formula(i, j, age, c):
    kind = tj_square_kind(i, j, age)
    return {"interior": 0, "last": -c_value(c, age + 1),
            "cross": 1 + c_value(c, age), "stable": 0}[kind]


def plain_counts(values):
    return {str(key): values[key] for key in sorted(values)}


def formula_certificate():
    states = overflow_states = stable_states = support_states = 0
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
                activated = age <= i and "N" in suffix_text(age)
                support_states += activated
                require(activated == (2 <= age <= i), (state, activated))
                value = north_layer(*state)
                require(value == north_direct_layer(*state) ==
                        envelope_layer(i, j, age, north_c) >= 1,
                        (state, value))
                envelope_checks += 1
                if age > i:
                    require(value == i + j, (state, "stable"))
                    stable_checks += 1
                observed = vertical_jump(north_layer, state)
                expected = vertical_formula(i, j, age, north_c)
                require(observed == expected, (state, observed, expected))
                vertical_counts[observed] += 1
                vertical_checks += 1
                require(horizontal_jump(north_layer, "T_i", state) ==
                        horizontal_formula("T_i", i, j, age, north_c) == 1 and
                        age_change(north_layer, "T_i", state) == 0,
                        (state, "Ti"))
                ti_checks += 1
                observed_tg = horizontal_jump(north_layer, "T_g", state)
                require(observed_tg == horizontal_formula("T_g", i, j, age, north_c),
                        (state, "Tg"))
                tg_jump_counts[observed_tg] += 1
                tg_checks += 1
                if j >= i + 2:
                    kind = tj_square_kind(i, j, age)
                    observed_tj = horizontal_jump(north_layer, "T_j", state)
                    change = age_change(north_layer, "T_j", state)
                    require(observed_tj == horizontal_formula("T_j", i, j, age, north_c) and
                            change == change_formula(i, j, age, north_c) and
                            age_change(north_layer, "T_g", state) == change,
                            (state, "Tj"))
                    tj_jump_counts[observed_tj] += 1
                    changes[kind][change] += 1
                    tj_checks += 1
    require((states, overflow_states, stable_states, support_states) ==
            (32509, 18271, 14238, 15022), "state census")
    require((envelope_checks, stable_checks, vertical_checks, ti_checks,
             tj_checks, tg_checks) ==
            (32509, 14238, 32509, 32509, 30856, 32509), "edge census")
    require(vertical_counts == Counter({0: 15834, 1: 15891, 2: 784}), vertical_counts)
    require(tj_jump_counts == Counter({-1: 729, 0: 17374, 1: 12753}), tj_jump_counts)
    require(tg_jump_counts == Counter({0: 756, 1: 18271, 2: 13482}), tg_jump_counts)
    require(changes == {"interior": Counter({0: 16618}),
                        "last": Counter({-1: 756}),
                        "cross": Counter({2: 729}),
                        "stable": Counter({0: 12753})}, changes)

    nonaffine_triples = []
    for age in range(2, 29):
        j = age + 3
        triple = [vertical_formula(i, j, age, north_c)
                  for i in (age, age + 1, age + 2)]
        observed = [vertical_jump(north_layer, (i, j, age))
                    for i in (age, age + 1, age + 2)]
        require(triple == observed == [2, 1, 1] and
                triple[0] - 2 * triple[1] + triple[2] == 1, (age, triple))
        nonaffine_triples.append({"age": age, "j": j, "vertical_jumps": triple})

    sequences = (("north", north_c), ("only_two", only_two_c),
                 ("only_three", only_three_c))
    generic_states = generic_tj_squares = positivity_ages = classification_ages = 0
    sample_age2_triples = {}
    for name, c in sequences:
        for n in range(3, GENERIC_MAX_ORDER + 1):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    rule = lambda x, y, a, fun=c: controlled_layer(x, y, a, fun)
                    value = rule(*state)
                    require(value == envelope_layer(i, j, age, c) >= 1,
                            (name, state, value))
                    require(vertical_jump(rule, state) == vertical_formula(i, j, age, c),
                            (name, state, "vertical"))
                    require(horizontal_jump(rule, "T_i", state) == 1 and
                            horizontal_jump(rule, "T_g", state) ==
                            horizontal_formula("T_g", i, j, age, c),
                            (name, state, "horizontal"))
                    if j >= i + 2:
                        require(horizontal_jump(rule, "T_j", state) ==
                                horizontal_formula("T_j", i, j, age, c) and
                                age_change(rule, "T_j", state) == change_formula(i, j, age, c),
                                (name, state, "Tj"))
                        generic_tj_squares += 1
                    generic_states += 1
        for age in range(FORMULA_MAX_ORDER + 1):
            r = anchor(age)
            require(positive_at_age(age, c) and
                    controlled_layer(r, r + 1, age, c) == r + age - c_value(c, age) >= 1,
                    (name, age, "positivity"))
            positivity_ages += 1
        for age in range(9):
            member = affine_age(age, c)
            if age >= 2:
                j = age + 3
                triple = [vertical_formula(i, j, age, c)
                          for i in (age, age + 1, age + 2)]
                second = triple[0] - 2 * triple[1] + triple[2]
                require(second == c_value(c, age + 1) and member == (second == 0),
                        (name, age, triple))
            else:
                values = [vertical_formula(i, 6, age, c) for i in (2, 3, 4)]
                require(member and len(set(values)) == 1, (name, age, values))
            classification_ages += 1
        sample_age2_triples[name] = [vertical_formula(i, 6, 2, c) for i in (2, 3, 4)]
    require((generic_states, generic_tj_squares) == (1365, 1092), "generic census")
    require((positivity_ages, classification_ages) == (183, 27), "age census")
    require(sample_age2_triples == {"north": [2, 1, 1], "only_two": [2, 2, 2],
                                    "only_three": [1, 0, 0]}, sample_age2_triples)
    require([affine_age(age, north_c) for age in range(9)] ==
            [True, True, False, False, False, False, False, False, False], "north ages")
    require(all(affine_age(age, only_two_c) for age in range(9)), "only two")

    def bad_c(age):
        validate_age(age)
        return 4 if age == 2 else 0
    require(not positive_at_age(2, bad_c) and controlled_layer(2, 3, 2, bad_c) == 0,
            "sharp positivity")

    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "states": states, "overflow_states": overflow_states,
        "stable_states": stable_states, "north_activated_support_states": support_states,
        "envelope_layer_checks": envelope_checks,
        "stable_calibration_checks": stable_checks,
        "vertical_edges_checked": vertical_checks, "Ti_edges_checked": ti_checks,
        "Tj_squares_checked": tj_checks, "Tg_squares_checked": tg_checks,
        "vertical_jump_counts": plain_counts(vertical_counts),
        "Tj_jump_counts": plain_counts(tj_jump_counts),
        "Tg_jump_counts": plain_counts(tg_jump_counts),
        "Tj_age_changes_by_kind": {kind: plain_counts(value) for kind, value in changes.items()},
        "north_nonaffine_triples": nonaffine_triples,
        "generic_sequences": [name for name, _ in sequences],
        "generic_sequence_orders": [3, GENERIC_MAX_ORDER],
        "generic_sequence_state_checks": generic_states,
        "generic_sequence_Tj_square_checks": generic_tj_squares,
        "generic_sequence_positivity_age_checks": positivity_ages,
        "generic_sequence_affine_classification_age_checks": classification_ages,
        "sample_age2_vertical_triples": sample_age2_triples,
        "positivity_bound_sharp_nonpositive_example": {"state": [2, 3, 2], "c2": 4, "layer": 0},
        "saved_target_read": False,
    }


def direct_path_certificate():
    paths, support_paths = {}, 0
    vertical_counts = Counter()
    for n in range(3, DIRECT_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                word = shallow_word(i, j, age)
                suffix = suffix_text(age)
                target = expected_pair_partition(n, i, j)
                activated = age <= i and "N" in suffix
                cells = path_cells(word)
                require(order(state) == n and len(word) == 2 * n and len(cells) == 4 and
                        cells == pair_cells(i, j) and word == birth_word(i, j) + suffix and
                        path_from_partition(n, target) == word and
                        root_filter_partition(n, word) == target and
                        activated == (2 <= age <= i) and
                        north_layer(*state) == north_direct_layer(*state) ==
                        envelope_layer(i, j, age, north_c) >= 1,
                        (state, word))
                paths[state] = {"path_word": word, "suffix": suffix,
                                "suffix_has_north": "N" in suffix,
                                "overflow": age <= i, "activated": activated}
                support_paths += activated
                vertical_counts[vertical_jump(north_layer, state)] += 1
    require(len(paths) == 165 and support_paths == 50, (len(paths), support_paths))
    require(vertical_counts == Counter({0: 70, 1: 79, 2: 16}), vertical_counts)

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
                before = north_layer(*h) - north_layer(*p)
                after = north_layer(*end) - north_layer(*u)
                change = after - before
                require(change == change_formula(*p, north_c), (p, change))
                counts[kind] += 1
                changes[kind][change] += 1
    require(counts == {"interior": 62, "last": 9, "cross": 6, "stable": 7} and
            (birth_squares, ne_squares) == (28, 56), counts)
    require(changes == {"interior": Counter({0: 62}), "last": Counter({-1: 9}),
                        "cross": Counter({2: 6}), "stable": Counter({0: 7})}, changes)

    def path_record(state):
        item = paths[state]
        return {"state": list(state), "order": order(state), "word": item["path_word"],
                "suffix": item["suffix"], "suffix_has_north": item["suffix_has_north"],
                "overflow": item["overflow"], "activated": item["activated"]}

    vertical_triple = []
    for i in range(2, 5):
        source, target = (i, 6, 2), (i, 6, 3)
        before, after = north_layer(*source), north_layer(*target)
        vertical_triple.append({"source": path_record(source), "target": path_record(target),
                                "layers_before_after": [before, after],
                                "vertical_jump": after - before})
    require([item["vertical_jump"] for item in vertical_triple] == [2, 1, 1] and
            [item["layers_before_after"] for item in vertical_triple] ==
            [[6, 8], [6, 7], [6, 7]], vertical_triple)

    def square_record(state):
        i, j, age = state
        states = [(i, j, age), (i + 1, j, age), (i, j, age + 1), (i + 1, j, age + 1)]
        layers = [north_layer(*item) for item in states]
        return {"kind": tj_square_kind(*state),
                "paths_P_H_UP_UH": [path_record(item) for item in states],
                "layers_P_H_UP_UH": layers,
                "Tj_jump_before_after_U": [layers[1] - layers[0], layers[3] - layers[2]],
                "Tj_age_change": layers[3] - layers[2] - layers[1] + layers[0]}

    interior, last, cross = (square_record((2, 4, 1)), square_record((2, 4, 2)),
                             square_record((2, 4, 3)))
    require(interior["layers_P_H_UP_UH"] == [4, 4, 4, 4] and
            interior["Tj_age_change"] == 0, interior)
    require(last["layers_P_H_UP_UH"] == [4, 4, 6, 5] and last["Tj_age_change"] == -1, last)
    require(cross["layers_P_H_UP_UH"] == [6, 5, 6, 7] and cross["Tj_age_change"] == 2, cross)
    require([spike_round149_layer(*state) for state in
             ((2, 4, 1), (3, 4, 1), (2, 4, 2), (3, 4, 2))] == [4, 4, 4, 5],
            "round149 contrast")

    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "square_source_orders": [3, DIRECT_SQUARE_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_north_activated_paths": support_paths,
        "actual_vertical_jump_counts": plain_counts(vertical_counts),
        "actual_complete_Tj_squares_checked": sum(counts.values()),
        "actual_birth_EE_squares": birth_squares,
        "actual_positive_NE_squares": ne_squares,
        "actual_squares_by_kind": counts,
        "actual_Tj_age_changes_by_kind": {kind: plain_counts(value) for kind, value in changes.items()},
        "path_word_suffix_area_cells_and_partition_inverse_checked": True,
        "north_nonaffine_vertical_actual_path_triple": vertical_triple,
        "north_interior_invariant_square": interior,
        "north_last_overflow_failure_square": last,
        "north_cross_change_two_square": cross,
        "round149_spike_interior_layers_for_contrast": [4, 4, 4, 5],
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis():
    formula = formula_certificate()
    direct = direct_path_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-suffix-north-activation-round150-v1",
            "round": 150, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "suffix_controlled_positivity_criterion_proved_arbitrary_order": True,
            "suffix_controlled_transport_proved_arbitrary_order": True,
            "round144_membership_criterion_proved_arbitrary_order": True,
            "north_support_selected_by_actual_suffix_geometry": True,
            "unit_amplitude_forced_by_actual_geometry": False,
            "north_rule_inside_round146_fixed_age_affine_class": True,
            "north_rule_outside_round144_longitudinal_affine_class": True,
            "north_rule_preserves_all_interior_Tj_age_invariance": True,
            "north_rule_fails_last_overflow_and_cross_symmetry": True,
            "round149_symmetric_collapse_hypotheses_hold_for_north_rule": False,
            "old_round144_order9_obstruction_covers_north_rule": False,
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
            "suffix_controlled_excess": "F(a,i)=c(a) on overflow a<=i; zero stable",
            "controlled_layer": "k_c=i+j-D-c(a) on overflow; i+j stable",
            "round146_parameters": "alpha(a)=1; omega(a)=r(a)-a+1+c(a)",
            "positivity_bound": "0<=c(a)<=r(a)+a-1, r(a)=max(2,a)",
            "round144_membership": "affine at every age iff c(a)=0 for all a>=3",
            "north_activation": "c_N(a)=1 iff S(a) contains N, equivalently a>=2",
            "unit_amplitude_status": "minimal positive normalization, not target-forced",
        },
        "arbitrary_order_theorems": {
            "positivity_iff_c_at_most_r_plus_age_minus_1": True,
            "stable_calibration_and_unit_Ti_for_every_nonnegative_c": True,
            "last_vertical_jump_is_1_plus_c_and_interior_is_1_plus_c_minus_next_c": True,
            "round144_membership_iff_all_c_vanish_from_age_3": True,
            "next_c_is_the_vertical_second_finite_difference": True,
            "Tj_jumps_are_0_0_minus_c_1_in_the_four_regions": True,
            "Tj_age_changes_are_0_minus_next_c_1_plus_c_0": True,
            "north_suffix_contains_N_iff_age_at_least_2": True,
            "north_rule_has_vertical_triple_2_1_1_at_every_age_at_least_2": True,
            "north_rule_is_inside_round146_but_outside_round144": True,
            "north_rule_preserves_interior_but_not_last_or_cross_symmetry": True,
            "geometry_does_not_force_unit_amplitude_or_actual_target_use": True,
            "actual_target_rule_follows": False,
        },
        "formula_certificate": formula,
        "direct_path_certificate": direct,
        "summary": {
            "formula_states": formula["states"],
            "formula_north_activated_support_states": formula["north_activated_support_states"],
            "formula_nonaffine_age_triples": len(formula["north_nonaffine_triples"]),
            "generic_sequence_state_checks": formula["generic_sequence_state_checks"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_north_activated_paths": direct["actual_north_activated_paths"],
            "direct_actual_complete_Tj_squares": direct["actual_complete_Tj_squares_checked"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "suffix_controls_c_but_overflow_window_sets_stable_excess_to_zero": True,
            "last_overflow_stable_truncation_is_the_nonaffine_mechanism": True,
            "not_every_suffix_controlled_rule_escapes_round144": True,
            "round149_collapse_requires_last_symmetry_which_north_rule_fails": True,
            "old_order9_obstruction_is_not_rerun_and_does_not_cover_this_nonmember": True,
            "unit_amplitude_is_not_forced_by_path_geometry_or_saved_target": True,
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
