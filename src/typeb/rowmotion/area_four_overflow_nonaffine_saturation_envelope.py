#!/usr/bin/env python3
"""Round 149: non-affine saturation envelopes and symmetric transport collapse.

For a round-146 Ti-invariant base with correction H, top-layer saturation gives
min(k,n-2), equivalently the correction envelope max(H,D), where
D=max(0,i-a+1).  Writing the excess as F=max(0,H-D) preserves positive layers,
stable calibration and the unit Ti jump.  Saturation absorbs the base exactly
when alpha(a)<=1 and omega(a)<=max(2,a)-a+1 at every age.

The excess gives closed vertical and four-region Tj formulas.  If the composite
retains interior and last-overflow Tj age invariance, then every vertical jump
is constant in i: V(a)=1+C(a)-C(a+1) for a=0,1 and V(a)=1+C(a) for a>=2, where
C(a)=F(a,r(a)).  Thus every such symmetric composite remains in the round-144
longitudinal affine class, although it need not remain in the round-146
fixed-age affine class.  A delayed-exceedance rule proves this strict point.

Without that symmetry, the saturated round-146 spike rule has vertical jumps
(0,1,1) at age one and exact interior/last square failures.  The round-138
uniform non-affine base is instead wholly absorbed.  No target is read.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_adaptive_terminal_decoding as aat
from typeb.rowmotion import area_four_overflow_boundary_symmetry as obs
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_overflow_top_layer_saturation as sat
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区非仿射饱和包络.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
DIRECT_SQUARE_MAX_ORDER = 11
KINDS = obs.KINDS
MOTIONS = hnc.MOTIONS
State = tuple[int, int, int]


class VerificationError(ValueError):
    """An envelope, transport, actual path, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def clock(i: int, j: int, age: int) -> int:
    """D_a(i)=max(0,i-a+1), the c=2 saturation correction."""
    hai.validate_state(i, j, age)
    return max(0, i - age + 1)


def base_correction(i: int, j: int, age: int, omega, alpha) -> int:
    return hai.correction(i, j, age, omega, alpha, hai.zero)


def excess(i: int, j: int, age: int, omega, alpha) -> int:
    """F=max(0,H-D); stable states automatically return zero."""
    return max(0, base_correction(i, j, age, omega, alpha) - clock(i, j, age))


def envelope_correction(i: int, j: int, age: int, omega, alpha) -> int:
    return clock(i, j, age) + excess(i, j, age, omega, alpha)


def envelope_layer(i: int, j: int, age: int, omega, alpha) -> int:
    hai.validate_state(i, j, age)
    return i + j - envelope_correction(i, j, age, omega, alpha)


def base_layer(i: int, j: int, age: int, omega, alpha) -> int:
    return hai.layer(i, j, age, omega, alpha, hai.zero)


def direct_envelope_layer(i: int, j: int, age: int, omega, alpha) -> int:
    return min(base_layer(i, j, age, omega, alpha), j + age - 1)


def basepoint_excess(age: int, omega, alpha) -> int:
    hai.validate_age(age)
    r = hai.anchor(age)
    return excess(r, r + 1, age, omega, alpha)


def absorption_criterion(age: int, omega, alpha) -> bool:
    """H<=D on the whole unbounded overflow ray iff these two bounds hold."""
    hai.validate_age(age)
    r = hai.anchor(age)
    return alpha(age) <= 1 and omega(age) <= r - age + 1


def generic_vertical_formula(i: int, j: int, age: int, omega, alpha) -> int:
    hai.validate_state(i, j, age)
    if age > i:
        return 0
    current = excess(i, j, age, omega, alpha)
    following = (0 if age == i else excess(i, j, age + 1, omega, alpha))
    return 1 + current - following


def generic_horizontal_formula(motion: str, i: int, j: int, age: int,
                               omega, alpha) -> int:
    hai.validate_state(i, j, age)
    require(motion in MOTIONS, motion)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        require(j >= i + 2, (i, j, age))
    end = hnc.horizontal(motion, (i, j, age))
    naive = 2 if motion == "T_g" else 1
    delta = (envelope_correction(*end, omega, alpha) -
             envelope_correction(i, j, age, omega, alpha))
    return naive - delta


def generic_tj_age_change(i: int, j: int, age: int, omega, alpha) -> int:
    """Closed four-region formula using only F and its first difference."""
    kind = obs.tj_square_kind(i, j, age)

    def F(x: int, a: int) -> int:
        return excess(x, j, a, omega, alpha)

    if kind == "interior":
        return (F(i + 1, age) - F(i, age) -
                F(i + 1, age + 1) + F(i, age + 1))
    if kind == "last":
        return F(i + 1, age) - F(i, age) - F(i + 1, age + 1)
    if kind == "cross":
        return 1 + F(i + 1, age)
    return 0


def spike_excess(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    return int((i, age) == (2, 2))


def spike_composite_correction(i: int, j: int, age: int) -> int:
    return clock(i, j, age) + spike_excess(i, j, age)


def spike_composite_layer(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    return i + j - spike_composite_correction(i, j, age)


def spike_vertical_formula(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    if age > i:
        return 0
    if (i, age) == (2, 1):
        return 0
    if (i, age) == (2, 2):
        return 2
    return 1


def spike_tj_age_change_formula(i: int, j: int, age: int) -> int:
    kind = obs.tj_square_kind(i, j, age)
    if kind == "interior" and (i, age) == (2, 1):
        return 1
    if kind == "last" and (i, age) == (2, 2):
        return -1
    if kind == "cross":
        return 1
    return 0


def delayed_delay(age: int) -> int:
    hai.validate_age(age)
    return max(0, 4 - age)


def delayed_omega(age: int) -> int:
    hai.validate_age(age)
    return {0: 2, 1: 1, 2: 0, 3: 1}.get(age, 2)


def delayed_alpha(age: int) -> int:
    hai.validate_age(age)
    return 2


def delayed_base_layer(i: int, j: int, age: int) -> int:
    return base_layer(i, j, age, delayed_omega, delayed_alpha)


def delayed_excess(i: int, j: int, age: int) -> int:
    d = clock(i, j, age)
    return max(0, d - delayed_delay(age))


def delayed_composite_correction(i: int, j: int, age: int) -> int:
    d = clock(i, j, age)
    return d + max(0, d - delayed_delay(age))


def delayed_composite_layer(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    return i + j - delayed_composite_correction(i, j, age)


def delayed_C(age: int) -> int:
    hai.validate_age(age)
    return int(age >= 4)


def delayed_u(age: int) -> int:
    hai.validate_age(age)
    require(age >= 1, age)
    return 1 if age <= 3 else 2


def delayed_vertical_formula(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    if age > i:
        return 0
    return 1 if age <= 3 else 2


def delayed_tj_age_change_formula(i: int, j: int, age: int) -> int:
    kind = obs.tj_square_kind(i, j, age)
    if kind == "cross":
        return 1 if age == 3 else 2
    return 0


def uniform_base_layer(i: int, j: int, age: int) -> int:
    """Round-138 non-affine uniform rule H*=max(0,i-r(a)-a)."""
    hai.validate_state(i, j, age)
    return i + j - aat.uniform_correction(i, j, age)


def formula_certificate() -> dict:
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
                require(aat.uniform_correction(i, j, age) <= d and
                        min(uniform_base_layer(*state), j + age - 1) ==
                        sat.saturated_layer(*state), (state, "uniform absorption"))
                absorption_checks += 1
                specifications = (
                    ("spike", hai.spike_omega, hai.zero, hai.spike_layer,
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
                    require(value == direct_envelope_layer(i, j, age, omega, alpha) ==
                            min(old, j + age - 1) == i + j - correction(*state) >= 1,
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
                    observed_vertical = hai.vertical_jump(rule, state)
                    expected_vertical = vertical_formula(i, j, age)
                    require(observed_vertical == expected_vertical ==
                            generic_vertical_formula(i, j, age, omega, alpha),
                            (name, state, observed_vertical, expected_vertical))
                    vertical_counts[name][observed_vertical] += 1
                    vertical_checks += 1
                    observed_ti = hai.horizontal_jump(rule, "T_i", state)
                    require(observed_ti == generic_horizontal_formula(
                        "T_i", i, j, age, omega, alpha) == 1 and
                        hai.horizontal_age_change(rule, "T_i", state) == 0,
                        (name, state, observed_ti))
                    ti_checks += 1
                    observed_tg = hai.horizontal_jump(rule, "T_g", state)
                    expected_tg = generic_horizontal_formula(
                        "T_g", i, j, age, omega, alpha)
                    observed_tg_change = hai.horizontal_age_change(rule, "T_g", state)
                    expected_tg_change = (generic_horizontal_formula(
                        "T_g", i, j, age + 1, omega, alpha) - expected_tg)
                    require(observed_tg == expected_tg and
                            observed_tg_change == expected_tg_change,
                            (name, state, "Tg"))
                    # Compare with the four-region formula only on legal Tj squares.
                    tg_jump_counts[name][observed_tg] += 1
                    tg_checks += 1
                    if j >= i + 2:
                        kind = obs.tj_square_kind(i, j, age)
                        observed_tj = hai.horizontal_jump(rule, "T_j", state)
                        change = obs.observed_tj_age_change(rule, state)
                        expected_change = change_formula(i, j, age)
                        require(observed_tj == generic_horizontal_formula(
                            "T_j", i, j, age, omega, alpha) and
                            change == expected_change ==
                            generic_tj_age_change(i, j, age, omega, alpha),
                            (name, state, observed_tj, change, expected_change))
                        require(hai.horizontal_age_change(rule, "T_g", state) == change,
                                (name, state, "Tg/Tj change"))
                        tj_jump_counts[name][observed_tj] += 1
                        changes[name][kind][change] += 1
                        tj_checks += 1
                if 1 <= age <= i:
                    expected_h = sum(delayed_u(ell) for ell in range(age, i + 1))
                    require(delayed_composite_correction(i, j, age) == expected_h,
                            (state, expected_h, delayed_composite_correction(i, j, age)))
                    delayed_affine_identities += 1
    require((states, overflow_states, stable_states) == (32509, 18271, 14238),
            (states, overflow_states, stable_states))
    require((base_positivity, min_identity, stable_checks, absorption_checks) ==
            (65018, 65018, 28476, 32509),
            (base_positivity, min_identity, stable_checks, absorption_checks))
    require((vertical_checks, ti_checks, tj_checks, tg_checks) ==
            (65018, 65018, 61712, 65018),
            (vertical_checks, ti_checks, tj_checks, tg_checks))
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
        r = hai.anchor(age)
        for omega, alpha in ((hai.general_omega, hai.general_alpha),
                             (hai.spike_omega, hai.zero),
                             (delayed_omega, delayed_alpha)):
            criterion = absorption_criterion(age, omega, alpha)
            initial = omega(age) - (r - age + 1)
            slope = alpha(age) - 1
            require(criterion == (initial <= 0 and slope <= 0),
                    (age, omega(age), alpha(age), criterion))
            absorption_ages += 1
    require(absorption_ages == 183, absorption_ages)
    require([delayed_C(age) for age in range(9)] == [0, 0, 0, 0, 1, 1, 1, 1, 1],
            "delayed basepoint excess")
    require([delayed_composite_correction(i, 8, 2) for i in range(2, 7)] ==
            [1, 2, 4, 6, 8], "horizontal kink")
    require([delayed_base_layer(i, 6, 2) for i in range(2, 5)] == [8, 7, 6] and
            [delayed_composite_layer(i, 6, 2) for i in range(2, 5)] == [7, 7, 6],
            "strict horizontal kink")
    require([hai.vertical_jump(spike_composite_layer, (i, 6, 1))
             for i in range(2, 5)] == [0, 1, 1], "non-affine vertical triple")

    def plain_counts(values: Counter) -> dict:
        return {str(key): values[key] for key in sorted(values)}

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


def direct_path_certificate() -> dict:
    paths: dict[State, dict] = {}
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
                    gsp.root_filter_partition(n, word) == target and
                    spike_composite_layer(*state) ==
                    min(hai.spike_layer(*state), j + age - 1) and
                    delayed_composite_layer(*state) ==
                    min(delayed_base_layer(*state), j + age - 1),
                    (state, word))
            paths[state] = record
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
                wp, wh, wu, we = (paths[state]["path_word"] for state in (p, h, u, end))
                suffix = "EE" if age == 0 else "NE"
                birth_squares += age == 0
                ne_squares += age >= 1
                require(wu == wp + suffix and we == wh + suffix,
                        (p, "actual square suffix"))
                kind = obs.tj_square_kind(i, j, age)
                counts[kind] += 1
                for name, rule, formula in (
                        ("spike", spike_composite_layer, spike_tj_age_change_formula),
                        ("delayed", delayed_composite_layer,
                         delayed_tj_age_change_formula)):
                    before = rule(*h) - rule(*p)
                    after = rule(*end) - rule(*u)
                    change = after - before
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

    def path_record(state: State) -> dict:
        return {"state": list(state), "order": hnc.order(state),
                "word": paths[state]["path_word"]}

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

    def square_record(state: State, rule) -> dict:
        i, j, age = state
        states = [(i, j, age), (i + 1, j, age),
                  (i, j, age + 1), (i + 1, j, age + 1)]
        layers = [rule(*item) for item in states]
        return {"kind": obs.tj_square_kind(i, j, age),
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

    def plain_counts(values: Counter) -> dict:
        return {str(key): values[key] for key in sorted(values)}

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


def build_analysis() -> dict:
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
