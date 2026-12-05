#!/usr/bin/env python3
"""Round 150: suffix-controlled overflow excess and north-suffix activation.

Let S(0) be empty and S(a)=EE(NE)^(a-1) for a>=1.  A nonnegative integer
sequence c(a), regarded as controlled by the suffix alone, gives the overflow
excess F(a,i)=c(a) for a<=i and F=0 in the stable range.  Thus
k_c=i+j-D-c(a) on overflow and k_c=i+j on stable states.  The rule is positive
on the whole infinite state space iff c(a)<=r(a)+a-1 at every age.  Its
vertical, horizontal and four-region square formulas have closed forms.

For every a>=2, the vertical jump is 1+c(a) on the last-overflow edge i=a and
1+c(a)-c(a+1) for i>a.  Consequently the whole rule belongs to the round-144
longitudinal affine class iff c(a)=0 for every a>=3.  A nonzero next value
c(a+1) is exactly the second finite difference of the triple at i=a,a+1,a+2.

The actual suffix contains N exactly when a>=2.  Its unit activation c_N(a)=1
for a>=2 (and zero otherwise) is therefore positive, stable-calibrated,
Ti-unit, inside the round-146 fixed-age affine class, yet outside round 144:
at every a>=2 the jumps at i=a,a+1,a+2 are (2,1,1).  It preserves every
interior Tj square, while every last-overflow square changes by -1 and every
stable-to-overflow square by +2.  Geometry selects the activation support;
unit size is only the minimal positive normalization, not a target-forced
amplitude.  No saved target is read and no solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from collections.abc import Callable
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_boundary_symmetry as obs
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_overflow_nonaffine_saturation_envelope as nse
from typeb.rowmotion import area_four_overflow_top_layer_saturation as sat
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区后缀北步激活.json"
FORMULA_MAX_ORDER = 60
GENERIC_MAX_ORDER = 16
DIRECT_MAX_ORDER = 12
DIRECT_SQUARE_MAX_ORDER = 11
KINDS = obs.KINDS
MOTIONS = hnc.MOTIONS
AgeFunction = Callable[[int], int]
State = tuple[int, int, int]


class VerificationError(ValueError):
    """A suffix, transport, positivity, actual path, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def suffix_text(age: int) -> str:
    hai.validate_age(age)
    return "" if age == 0 else "EE" + "NE" * (age - 1)


def suffix_has_north(age: int) -> bool:
    return "N" in suffix_text(age)


def c_value(c: AgeFunction, age: int) -> int:
    hai.validate_age(age)
    value = c(age)
    require(type(value) is int and value >= 0, (age, value))
    return value


def north_c(age: int) -> int:
    """Unit activation precisely when the actual suffix contains a north step."""
    return int(suffix_has_north(age))


def only_two_c(age: int) -> int:
    hai.validate_age(age)
    return int(age == 2)


def only_three_c(age: int) -> int:
    hai.validate_age(age)
    return int(age == 3)


def one(age: int) -> int:
    hai.validate_age(age)
    return 1


def base_omega(age: int, c: AgeFunction) -> int:
    """Round-146 parameters for H=D+c(a) on overflow."""
    return hai.anchor(age) - age + 1 + c_value(c, age)


def north_omega(age: int) -> int:
    return base_omega(age, north_c)


def controlled_correction(i: int, j: int, age: int, c: AgeFunction) -> int:
    hai.validate_state(i, j, age)
    if age > i:
        return 0
    return i - age + 1 + c_value(c, age)


def controlled_layer(i: int, j: int, age: int, c: AgeFunction) -> int:
    hai.validate_state(i, j, age)
    return i + j - controlled_correction(i, j, age, c)


def north_correction(i: int, j: int, age: int) -> int:
    return controlled_correction(i, j, age, north_c)


def north_layer(i: int, j: int, age: int) -> int:
    return controlled_layer(i, j, age, north_c)


def north_direct_layer(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    return sat.saturated_layer(i, j, age) - int(2 <= age <= i)


def positivity_age_bound(age: int, c: AgeFunction) -> int:
    """Largest allowed c(a), namely r(a)+a-1."""
    hai.validate_age(age)
    return hai.anchor(age) + age - 1


def positive_at_age(age: int, c: AgeFunction) -> bool:
    return c_value(c, age) <= positivity_age_bound(age, c)


def round144_affine_age(age: int, c: AgeFunction) -> bool:
    """Whether V_a(i) is affine on its whole unbounded overflow ray."""
    hai.validate_age(age)
    return age <= 1 or c_value(c, age + 1) == 0


def vertical_formula(i: int, j: int, age: int, c: AgeFunction) -> int:
    hai.validate_state(i, j, age)
    if age > i:
        return 0
    current = c_value(c, age)
    if age == i:
        require(age >= 2, (i, j, age))
        return 1 + current
    return 1 + current - c_value(c, age + 1)


def horizontal_formula(motion: str, i: int, j: int, age: int,
                       c: AgeFunction) -> int:
    hai.validate_state(i, j, age)
    require(motion in MOTIONS, motion)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        kind = obs.tj_square_kind(i, j, age)
        if kind in ("interior", "last"):
            return 0
        if kind == "cross":
            return -c_value(c, age)
        return 1
    if age <= i:
        return 1
    if age == i + 1:
        return 1 - c_value(c, age)
    return 2


def tj_age_change_formula(i: int, j: int, age: int, c: AgeFunction) -> int:
    kind = obs.tj_square_kind(i, j, age)
    if kind == "interior":
        return 0
    if kind == "last":
        return -c_value(c, age + 1)
    if kind == "cross":
        return 1 + c_value(c, age)
    return 0


def north_vertical_formula(i: int, j: int, age: int) -> int:
    return vertical_formula(i, j, age, north_c)


def north_horizontal_formula(motion: str, i: int, j: int, age: int) -> int:
    return horizontal_formula(motion, i, j, age, north_c)


def north_tj_age_change_formula(i: int, j: int, age: int) -> int:
    return tj_age_change_formula(i, j, age, north_c)


def plain_counts(values: Counter) -> dict:
    return {str(key): values[key] for key in sorted(values)}


def formula_certificate() -> dict:
    states = overflow_states = stable_states = support_states = 0
    envelope_checks = stable_checks = vertical_checks = 0
    ti_checks = tj_checks = tg_checks = 0
    vertical_counts: Counter = Counter()
    tj_jump_counts: Counter = Counter()
    tg_jump_counts: Counter = Counter()
    changes = {kind: Counter() for kind in KINDS}
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                states += 1
                overflow_states += age <= i
                stable_states += age > i
                activated = age <= i and suffix_has_north(age)
                support_states += activated
                require(activated == (2 <= age <= i), (state, activated))
                value = north_layer(*state)
                require(value == north_direct_layer(*state) ==
                        nse.envelope_layer(i, j, age, north_omega, one) >= 1,
                        (state, value, "positive envelope"))
                require(north_correction(*state) ==
                        nse.envelope_correction(i, j, age, north_omega, one),
                        (state, "controlled excess"))
                envelope_checks += 1
                if age > i:
                    require(value == i + j and north_correction(*state) == 0,
                            (state, "stable calibration"))
                    stable_checks += 1
                observed_vertical = hai.vertical_jump(north_layer, state)
                expected_vertical = north_vertical_formula(*state)
                require(observed_vertical == expected_vertical ==
                        nse.generic_vertical_formula(i, j, age, north_omega, one),
                        (state, observed_vertical, expected_vertical))
                vertical_counts[observed_vertical] += 1
                vertical_checks += 1
                require(hai.horizontal_jump(north_layer, "T_i", state) ==
                        north_horizontal_formula("T_i", *state) == 1 and
                        hai.horizontal_age_change(north_layer, "T_i", state) == 0,
                        (state, "Ti"))
                ti_checks += 1
                observed_tg = hai.horizontal_jump(north_layer, "T_g", state)
                require(observed_tg == north_horizontal_formula("T_g", *state) ==
                        nse.generic_horizontal_formula("T_g", i, j, age,
                                                       north_omega, one),
                        (state, "Tg", observed_tg))
                tg_jump_counts[observed_tg] += 1
                tg_checks += 1
                if j >= i + 2:
                    kind = obs.tj_square_kind(*state)
                    observed_tj = hai.horizontal_jump(north_layer, "T_j", state)
                    change = obs.observed_tj_age_change(north_layer, state)
                    require(observed_tj == north_horizontal_formula("T_j", *state) ==
                            nse.generic_horizontal_formula("T_j", i, j, age,
                                                           north_omega, one) and
                            change == north_tj_age_change_formula(*state) ==
                            nse.generic_tj_age_change(i, j, age, north_omega, one),
                            (state, "Tj", observed_tj, change))
                    require(hai.horizontal_age_change(north_layer, "T_g", state) ==
                            change, (state, "Tg/Tj age change"))
                    tj_jump_counts[observed_tj] += 1
                    changes[kind][change] += 1
                    tj_checks += 1
    require((states, overflow_states, stable_states, support_states) ==
            (32509, 18271, 14238, 15022),
            (states, overflow_states, stable_states, support_states))
    require((envelope_checks, stable_checks, vertical_checks, ti_checks,
             tj_checks, tg_checks) ==
            (32509, 14238, 32509, 32509, 30856, 32509),
            (envelope_checks, stable_checks, vertical_checks, ti_checks,
             tj_checks, tg_checks))
    require(vertical_counts == Counter({0: 15834, 1: 15891, 2: 784}),
            vertical_counts)
    require(tj_jump_counts == Counter({-1: 729, 0: 17374, 1: 12753}),
            tj_jump_counts)
    require(tg_jump_counts == Counter({0: 756, 1: 18271, 2: 13482}),
            tg_jump_counts)
    require(changes == {
        "interior": Counter({0: 16618}),
        "last": Counter({-1: 756}),
        "cross": Counter({2: 729}),
        "stable": Counter({0: 12753})}, changes)

    nonaffine_triples = []
    for age in range(2, 29):
        j = age + 3
        triple = [north_vertical_formula(i, j, age)
                  for i in (age, age + 1, age + 2)]
        observed = [hai.vertical_jump(north_layer, (i, j, age))
                    for i in (age, age + 1, age + 2)]
        require(triple == observed == [2, 1, 1] and
                triple[0] - 2 * triple[1] + triple[2] == 1,
                (age, triple, observed))
        nonaffine_triples.append({"age": age, "j": j, "vertical_jumps": triple})

    sequences = (("north", north_c), ("only_two", only_two_c),
                 ("only_three", only_three_c))
    generic_states = generic_tj_squares = 0
    positivity_ages = classification_ages = 0
    sample_age2_triples = {}
    for name, c in sequences:
        omega = lambda age, fun=c: base_omega(age, fun)
        for n in range(3, GENERIC_MAX_ORDER + 1):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    rule = lambda x, y, a, fun=c: controlled_layer(x, y, a, fun)
                    value = rule(*state)
                    require(value == nse.envelope_layer(i, j, age, omega, one) >= 1,
                            (name, state, value))
                    require(hai.vertical_jump(rule, state) ==
                            vertical_formula(*state, c) ==
                            nse.generic_vertical_formula(i, j, age, omega, one),
                            (name, state, "generic vertical"))
                    require(hai.horizontal_jump(rule, "T_i", state) == 1 and
                            hai.horizontal_jump(rule, "T_g", state) ==
                            horizontal_formula("T_g", *state, c),
                            (name, state, "generic horizontal"))
                    if j >= i + 2:
                        require(hai.horizontal_jump(rule, "T_j", state) ==
                                horizontal_formula("T_j", *state, c) and
                                obs.observed_tj_age_change(rule, state) ==
                                tj_age_change_formula(*state, c) ==
                                nse.generic_tj_age_change(i, j, age, omega, one),
                                (name, state, "generic Tj"))
                        generic_tj_squares += 1
                    generic_states += 1
        for age in range(FORMULA_MAX_ORDER + 1):
            r = hai.anchor(age)
            require(positive_at_age(age, c) and
                    controlled_layer(r, r + 1, age, c) ==
                    r + age - c_value(c, age) >= 1,
                    (name, age, "minimum positivity"))
            positivity_ages += 1
        for age in range(9):
            member = round144_affine_age(age, c)
            if age >= 2:
                j = age + 3
                triple = [vertical_formula(i, j, age, c)
                          for i in (age, age + 1, age + 2)]
                second = triple[0] - 2 * triple[1] + triple[2]
                require(second == c_value(c, age + 1) and
                        member == (second == 0), (name, age, triple, member))
            else:
                values = [vertical_formula(i, 6, age, c) for i in (2, 3, 4)]
                require(member and len(set(values)) == 1, (name, age, values))
            classification_ages += 1
        sample_age2_triples[name] = [vertical_formula(i, 6, 2, c)
                                     for i in (2, 3, 4)]
    require((generic_states, generic_tj_squares) == (1365, 1092),
            (generic_states, generic_tj_squares))
    require((positivity_ages, classification_ages) == (183, 27),
            (positivity_ages, classification_ages))
    require(sample_age2_triples == {"north": [2, 1, 1],
                                    "only_two": [2, 2, 2],
                                    "only_three": [1, 0, 0]},
            sample_age2_triples)
    require([round144_affine_age(age, north_c) for age in range(9)] ==
            [True, True, False, False, False, False, False, False, False],
            "north affine ages")
    require(all(round144_affine_age(age, only_two_c) for age in range(9)),
            "a single age-two activation remains affine")

    def bad_c(age: int) -> int:
        hai.validate_age(age)
        return 4 if age == 2 else 0
    require(not positive_at_age(2, bad_c) and
            controlled_layer(2, 3, 2, bad_c) == 0,
            "positivity bound is sharp at age two")

    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "states": states, "overflow_states": overflow_states,
        "stable_states": stable_states,
        "north_activated_support_states": support_states,
        "envelope_layer_checks": envelope_checks,
        "stable_calibration_checks": stable_checks,
        "vertical_edges_checked": vertical_checks,
        "Ti_edges_checked": ti_checks, "Tj_squares_checked": tj_checks,
        "Tg_squares_checked": tg_checks,
        "vertical_jump_counts": plain_counts(vertical_counts),
        "Tj_jump_counts": plain_counts(tj_jump_counts),
        "Tg_jump_counts": plain_counts(tg_jump_counts),
        "Tj_age_changes_by_kind": {kind: plain_counts(value)
                                   for kind, value in changes.items()},
        "north_nonaffine_triples": nonaffine_triples,
        "generic_sequences": [name for name, _ in sequences],
        "generic_sequence_orders": [3, GENERIC_MAX_ORDER],
        "generic_sequence_state_checks": generic_states,
        "generic_sequence_Tj_square_checks": generic_tj_squares,
        "generic_sequence_positivity_age_checks": positivity_ages,
        "generic_sequence_affine_classification_age_checks": classification_ages,
        "sample_age2_vertical_triples": sample_age2_triples,
        "positivity_bound_sharp_nonpositive_example": {
            "state": [2, 3, 2], "c2": 4, "layer": 0},
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    paths: dict[State, dict] = {}
    support_paths = 0
    vertical_counts: Counter = Counter()
    for n in range(3, DIRECT_MAX_ORDER + 1):
        census = asow.pair_census(n, direct=True, include_records=True)
        for record in census["records"]:
            state = record["pair_i"], record["pair_j"], record["age"]
            i, j, age = state
            word = record["path_word"]
            suffix = suffix_text(age)
            target = asf.cross_pair_target(n, i, j)
            activated = age <= i and "N" in suffix
            require(hnc.order(state) == n and research.area(word) == 4 and
                    research.path_cells(word) == asow.pair_cells(i, j) and
                    word == asow.shallow_pair_word(i, j, age) ==
                    asow.birth_word(i, j) + suffix and
                    gsp.path_from_partition(n, target) == word and
                    gsp.root_filter_partition(n, word) == target and
                    activated == (2 <= age <= i) and
                    north_layer(*state) == north_direct_layer(*state) ==
                    nse.envelope_layer(i, j, age, north_omega, one) >= 1,
                    (state, word))
            paths[state] = {**record, "suffix": suffix,
                            "suffix_has_north": "N" in suffix,
                            "overflow": age <= i, "activated": activated}
            support_paths += activated
            vertical_counts[hai.vertical_jump(north_layer, state)] += 1
    require(len(paths) == 165 and support_paths == 50,
            (len(paths), support_paths))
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
                require(all(state in paths for state in (p, h, u, end)),
                        (p, h, u, end))
                wp, wh, wu, we = (paths[state]["path_word"] for state in (p, h, u, end))
                extension = "EE" if age == 0 else "NE"
                birth_squares += age == 0
                ne_squares += age >= 1
                require(wu == wp + extension and we == wh + extension,
                        (p, "actual suffix square"))
                kind = obs.tj_square_kind(*p)
                before = north_layer(*h) - north_layer(*p)
                after = north_layer(*end) - north_layer(*u)
                change = after - before
                require(change == north_tj_age_change_formula(*p),
                        (p, change, "actual square"))
                counts[kind] += 1
                changes[kind][change] += 1
    require(counts == {"interior": 62, "last": 9, "cross": 6, "stable": 7} and
            (birth_squares, ne_squares) == (28, 56), counts)
    require(changes == {
        "interior": Counter({0: 62}), "last": Counter({-1: 9}),
        "cross": Counter({2: 6}), "stable": Counter({0: 7})}, changes)

    def path_record(state: State) -> dict:
        item = paths[state]
        return {"state": list(state), "order": hnc.order(state),
                "word": item["path_word"], "suffix": item["suffix"],
                "suffix_has_north": item["suffix_has_north"],
                "overflow": item["overflow"], "activated": item["activated"]}

    vertical_triple = []
    for i in range(2, 5):
        source, target = (i, 6, 2), (i, 6, 3)
        before, after = north_layer(*source), north_layer(*target)
        vertical_triple.append({
            "source": path_record(source), "target": path_record(target),
            "layers_before_after": [before, after],
            "vertical_jump": after - before})
    require([item["vertical_jump"] for item in vertical_triple] == [2, 1, 1] and
            [item["layers_before_after"] for item in vertical_triple] ==
            [[6, 8], [6, 7], [6, 7]], vertical_triple)

    def square_record(state: State) -> dict:
        i, j, age = state
        states = [(i, j, age), (i + 1, j, age),
                  (i, j, age + 1), (i + 1, j, age + 1)]
        layers = [north_layer(*item) for item in states]
        return {"kind": obs.tj_square_kind(*state),
                "paths_P_H_UP_UH": [path_record(item) for item in states],
                "layers_P_H_UP_UH": layers,
                "Tj_jump_before_after_U": [layers[1] - layers[0],
                                             layers[3] - layers[2]],
                "Tj_age_change": layers[3] - layers[2] - layers[1] + layers[0]}

    interior = square_record((2, 4, 1))
    last = square_record((2, 4, 2))
    cross = square_record((2, 4, 3))
    require(interior["layers_P_H_UP_UH"] == [4, 4, 4, 4] and
            interior["Tj_age_change"] == 0, interior)
    require(last["layers_P_H_UP_UH"] == [4, 4, 6, 5] and
            last["Tj_age_change"] == -1, last)
    require(cross["layers_P_H_UP_UH"] == [6, 5, 6, 7] and
            cross["Tj_age_change"] == 2, cross)
    require([nse.spike_composite_layer(*state) for state in
             ((2, 4, 1), (3, 4, 1), (2, 4, 2), (3, 4, 2))] == [4, 4, 4, 5],
            "round-149 interior contrast remains fixed")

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
        "actual_Tj_age_changes_by_kind": {kind: plain_counts(value)
                                          for kind, value in changes.items()},
        "path_word_suffix_area_cells_and_partition_inverse_checked": True,
        "north_nonaffine_vertical_actual_path_triple": vertical_triple,
        "north_interior_invariant_square": interior,
        "north_last_overflow_failure_square": last,
        "north_cross_change_two_square": cross,
        "round149_spike_interior_layers_for_contrast": [4, 4, 4, 5],
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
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
            "formula_north_activated_support_states": formula[
                "north_activated_support_states"],
            "formula_nonaffine_age_triples": len(formula["north_nonaffine_triples"]),
            "generic_sequence_state_checks": formula["generic_sequence_state_checks"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_north_activated_paths": direct["actual_north_activated_paths"],
            "direct_actual_complete_Tj_squares": direct[
                "actual_complete_Tj_squares_checked"],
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
