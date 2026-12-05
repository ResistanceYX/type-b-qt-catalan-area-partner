#!/usr/bin/env python3
"""Standard-library independent replay of the round-146 witness.

No project module or saved-target file is read.  The age-wise normal form,
interior/last-overflow jump formulas, explicit nonaffine rule, full-invariance
collapse, and actual path examples are rebuilt independently.  The witness is
compared both field by field and byte for byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向年龄不变.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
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
        require(i + 1 < j, state)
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


def horizontal_jump(rule, motion, state):
    end = horizontal(motion, state)
    return rule(*end) - rule(*state)


def vertical_jump(rule, state):
    i, j, age = state
    return rule(i, j, age + 1) - rule(*state)


def vertical_closed_formula(i, j, age, omega, alpha):
    validate_state(i, j, age)
    if age > i:
        return 0
    current = correction(i, j, age, omega, alpha, zero)
    if age == i:
        require(age >= 2 and current == omega(age), (i, j, age, current))
        return current
    return current - correction(i, j, age + 1, omega, alpha, zero)


def interior_update_parameters(age, omega, alpha):
    validate_age(age)
    u = (omega(age) - omega(age + 1) - alpha(age) * anchor(age) +
         alpha(age + 1) * anchor(age + 1))
    return u, alpha(age) - alpha(age + 1)


def boundary_spike(age, omega, alpha):
    validate_age(age)
    require(age >= 2, age)
    return omega(age + 1) - alpha(age + 1)


def recovered_parameters(rule, age):
    r = anchor(age)
    H = lambda i, j: i + j - rule(i, j, age)
    omega = H(r, r + 1)
    return omega, H(r + 1, r + 2) - H(r, r + 2), H(r, r + 2) - omega


def full_vertical_formula(i, j, age):
    validate_state(i, j, age)
    if age > i:
        return 0
    if age == 0:
        return full_omega(0) - full_omega(1)
    if age == 1:
        return full_omega(1) - full_omega(2)
    return full_omega(2) if age == 2 else 0


def normal_form_certificate():
    positions = recovered_ages = interior_edges = boundary_edges = 0
    for age in range(13):
        recovered = recovered_parameters(general_layer, age)
        expected = general_omega(age), general_alpha(age), 0
        require(recovered == expected, (age, recovered, expected))
        recovered_ages += 1
        r = anchor(age)
        omega, alpha, beta = recovered
        for i in range(r, r + 7):
            for j in range(i + 1, r + 10):
                observed = i + j - general_layer(i, j, age)
                normal = omega + alpha * (i - r) + beta * (j - r - 1)
                require(observed == normal, (age, i, j, observed, normal))
                positions += 1
        for i in range(r, r + 7):
            j = i + 1
            observed = vertical_jump(general_layer, (i, j, age))
            closed = vertical_closed_formula(i, j, age, general_omega,
                                             general_alpha)
            require(observed == closed, (age, i, j, observed, closed))
            u, v = interior_update_parameters(age, general_omega, general_alpha)
            if age < i:
                require(observed == u + i * v, (age, i, observed, u, v))
                interior_edges += 1
            elif age == i:
                spike = boundary_spike(age, general_omega, general_alpha)
                require(observed == u + i * v + spike ==
                        omega + alpha * (i - r), (age, i, observed, u, v, spike))
                boundary_edges += 1
    require(recovered_ages == 13 and positions > 0 and boundary_edges > 0,
            (recovered_ages, positions, boundary_edges))
    for age in range(31):
        r = anchor(age)
        require(spike_omega(age) <= 2 * r and
                2 * r + 1 - spike_omega(age) >= 1, (age, r))
        if age < 3:
            require(full_omega(age) <= 4, age)
        else:
            require(full_omega(age) == 0, age)
    return {
        "ages_with_three_point_parameter_recovery": recovered_ages,
        "normal_form_positions_checked": positions,
        "interior_affine_NE_edges_checked": interior_edges,
        "last_overflow_boundary_edges_checked": boundary_edges,
        "recovery_points": "H(r,r+1), H(r,r+2)-H(r,r+1), H(r+1,r+2)-H(r,r+2)",
        "Ti_invariant_normal_form": (
            "H=omega(a)+alpha(a)*(i-r(a)) on a<=i; H=0 on a>i; beta(a)=0"
        ),
        "positivity_criterion": "omega(a)<=2*r(a) and alpha(a)<=2 on every overflow age",
        "spike_rule_minimum_layer_at_each_age": "2*r(a)+1-omega(a)>=1",
        "full_rule_late_parameters_vanish": True,
        "saved_target_read": False,
    }


def formula_certificate():
    states = overflow_states = stable_states = 0
    interior_edges = boundary_edges = nonzero_spikes = 0
    ti_squares = tj_squares = tg_squares = 0
    full_ti = full_tj = full_tg = 0
    spiked_tj_changes = 0
    spike_overflow_edges = {motion: 0 for motion in MOTIONS}
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                validate_state(*state)
                require(order(state) == n, state)
                states += 1
                spike = spike_layer(i, j, age)
                full = full_layer(i, j, age)
                require(spike >= 1 and full >= 1, (state, spike, full))
                require(vertical_jump(general_layer, state) ==
                        vertical_closed_formula(i, j, age, general_omega,
                                                general_alpha), state)
                require(vertical_jump(spike_layer, state) ==
                        vertical_closed_formula(i, j, age, spike_omega, zero),
                        state)
                require(vertical_jump(full_layer, state) ==
                        full_vertical_formula(i, j, age), state)
                if age <= i:
                    overflow_states += 1
                    require(correction(i, j, age, spike_omega, zero, zero) ==
                            spike_omega(age), state)
                    r = anchor(age)
                    require(spike >= 2 * r + 1 - spike_omega(age) >= 1,
                            (state, spike))
                    u, v = interior_update_parameters(age, general_omega,
                                                      general_alpha)
                    observed = vertical_jump(general_layer, state)
                    if age < i:
                        require(observed == u + i * v, (state, observed, u, v))
                        interior_edges += 1
                    else:
                        spike_value = boundary_spike(age, general_omega,
                                                     general_alpha)
                        require(observed == u + i * v + spike_value,
                                (state, observed, u, v, spike_value))
                        boundary_edges += 1
                    demo_u, demo_v = interior_update_parameters(age, spike_omega,
                                                                zero)
                    if age == i:
                        demo_spike = boundary_spike(age, spike_omega, zero)
                        require(vertical_jump(spike_layer, state) ==
                                demo_u + i * demo_v + demo_spike,
                                (state, demo_u, demo_v, demo_spike))
                        nonzero_spikes += demo_spike != 0
                else:
                    stable_states += 1
                    require(spike == i + j and full == i + j, state)
                for motion in MOTIONS:
                    if motion == "T_j" and i + 1 >= j:
                        continue
                    before = horizontal_jump(spike_layer, motion, state)
                    after = horizontal_jump(spike_layer, motion,
                                            (i, j, age + 1))
                    full_before = horizontal_jump(full_layer, motion, state)
                    full_after = horizontal_jump(full_layer, motion,
                                                 (i, j, age + 1))
                    naive = 2 if motion == "T_g" else 1
                    require(full_before == full_after == naive,
                            (state, motion, full_before, full_after))
                    if motion == "T_i":
                        ti_squares += 1
                        full_ti += 1
                        require(before == after == 1, (state, before, after))
                    elif motion == "T_j":
                        tj_squares += 1
                        full_tj += 1
                        spiked_tj_changes += before != after
                    else:
                        tg_squares += 1
                        full_tg += 1
                    if age <= i:
                        require(before == naive, (state, motion, before, naive))
                        spike_overflow_edges[motion] += 1
    require((states, overflow_states, stable_states) == (32509, 18271, 14238),
            (states, overflow_states, stable_states))
    require((interior_edges, boundary_edges, nonzero_spikes) ==
            (17487, 784, 784), (interior_edges, boundary_edges, nonzero_spikes))
    require((ti_squares, tj_squares, tg_squares) == (32509, 30856, 32509),
            (ti_squares, tj_squares, tg_squares))
    require((full_ti, full_tj, full_tg) ==
            (ti_squares, tj_squares, tg_squares), "full invariance counts")
    require(spiked_tj_changes == 1485, spiked_tj_changes)
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "shallow_states_checked": states,
        "overflow_states_checked": overflow_states,
        "stable_states_checked": stable_states,
        "general_Ti_invariant_vertical_formulas_checked": states,
        "interior_affine_NE_edges_checked": interior_edges,
        "last_overflow_boundary_edges_checked": boundary_edges,
        "nonzero_demo_boundary_spikes_checked": nonzero_spikes,
        "spike_rule_positive_stable_calibrated_and_Ti_age_invariant": True,
        "spike_rule_Ti_squares_checked": ti_squares,
        "spike_rule_Tj_squares_checked": tj_squares,
        "spike_rule_Tg_squares_checked": tg_squares,
        "spike_rule_nonzero_Tj_horizontal_age_changes": spiked_tj_changes,
        "spike_rule_uniform_overflow_edges_by_motion": spike_overflow_edges,
        "full_rule_Ti_age_invariant_squares": full_ti,
        "full_rule_Tj_age_invariant_squares": full_tj,
        "full_rule_Tg_age_invariant_squares": full_tg,
        "full_rule_all_horizontal_jumps_are_naive": True,
        "full_rule_all_layers_positive_and_stable_calibrated": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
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
                require(len(ideal) == 4 and ideal == pair_cells(i, j) and
                        root_filter_partition(n, word) == target and
                        path_from_partition(n, target) == word,
                        (state, word, target))
                require(spike_layer(*state) >= 1 and full_layer(*state) >= 1, state)
                if age > i:
                    require(spike_layer(*state) == full_layer(*state) == i + j, state)
                paths[state] = {"path_word": word}
    require(len(paths) == 165, len(paths))
    triple = []
    for i in (2, 3, 4):
        old_state, new_state = (i, 6, 2), (i, 6, 3)
        require(order(old_state) == 9 and order(new_state) == 10,
                (old_state, new_state))
        old_word = paths[old_state]["path_word"]
        new_word = paths[new_state]["path_word"]
        require(new_word == old_word + "NE", (old_state, old_word, new_word))
        old_layer = spike_layer(*old_state)
        new_layer = spike_layer(*new_state)
        triple.append({
            "pair_i": i, "pair_j": 6, "old_order": 9, "new_order": 10,
            "old_age": 2, "new_age": 3,
            "old_word": old_word, "new_word": new_word,
            "old_layer": old_layer, "new_layer": new_layer,
            "NE_jump": new_layer - old_layer,
            "old_is_last_overflow": i == 2,
            "partition_inverse_prevalidated": True,
        })
    require([record["old_layer"] for record in triple] == [6, 7, 8], triple)
    require([record["new_layer"] for record in triple] == [8, 8, 9], triple)
    require([record["NE_jump"] for record in triple] == [2, 1, 1], triple)
    u, v = interior_update_parameters(2, spike_omega, zero)
    spike = boundary_spike(2, spike_omega, zero)
    require((u, v, spike) == (1, 0, 1), (u, v, spike))
    p, hp = (2, 4, 2), (3, 4, 2)
    up, uhp = (2, 4, 3), (3, 4, 3)
    before = spike_layer(*hp) - spike_layer(*p)
    after = spike_layer(*uhp) - spike_layer(*up)
    require((before, after) == (1, 0), (before, after))
    tj_example = {
        "states_P_H_UP_UH": [list(p), list(hp), list(up), list(uhp)],
        "orders_P_H_UP_UH": [7, 7, 8, 8],
        "words_P_H_UP_UH": [paths[state]["path_word"]
                              for state in (p, hp, up, uhp)],
        "layers_P_H_UP_UH": [spike_layer(*state) for state in (p, hp, up, uhp)],
        "Tj_jump_before_after_NE": [before, after],
        "Ti_age_invariance_does_not_imply_Tj_age_invariance": True,
    }
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "path_area_cells_area_and_partition_inverse_checked": True,
        "both_explicit_rules_positive_on_every_actual_path": True,
        "nonaffine_age2_NE_triple": triple,
        "age2_interior_affine_parameters_u_v": [u, v],
        "age2_last_overflow_spike": spike,
        "no_single_u_plus_i_v_fits_the_three_jumps": True,
        "Tj_age_variance_example": tj_example,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis():
    normal = normal_form_certificate()
    formula = formula_certificate()
    direct = direct_path_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-horizontal-age-invariance-round146-v1",
            "round": 146, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "Ti_age_invariance_classified_arbitrary_order": True,
            "last_overflow_boundary_spike_formula_proved": True,
            "positive_nonaffine_explicit_rule_constructed": True,
            "full_Ti_Tj_age_invariance_collapses_to_early_ages": True,
            "stable_i_plus_j_calibration_remains_an_assumption": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "state": "(i,j,a), i>=2, j>i, a>=0; order n=j+a+1",
            "overflow_and_stable": "overflow a<=i; stable a>=i+1; stable layer k=i+j",
            "uniform_overflow_form": (
                "H=omega(a)+alpha(a)*(i-r)+beta(a)*(j-r-1), r=max(2,a)"
            ),
            "Ti_age_invariance": "k(i,j+1,a+1)-k(i,j,a+1)=k(i,j+1,a)-k(i,j,a)",
            "interior_NE": "a<i, so both ages a,a+1 are overflow",
            "last_overflow_NE": "a=i>=2, so age a+1 is stable",
            "boundary_spike": "Sigma(a)=omega(a+1)-alpha(a+1)",
        },
        "arbitrary_order_theorems": {
            "Ti_horizontal_age_invariance_iff_beta_zero": True,
            "Ti_age_invariance_forces_horizontal_Ti_jump_one_everywhere": True,
            "positive_Ti_invariant_class_iff_omega_at_most_2r_and_alpha_at_most_2": True,
            "interior_NE_jump_is_affine_in_i": True,
            "last_overflow_jump_differs_by_boundary_spike": True,
            "round144_affine_update_within_this_class_iff_all_spikes_zero": True,
            "explicit_positive_spike_rule_is_outside_round144_affine_update": True,
            "Ti_and_Tj_age_invariance_force_alpha_zero_and_omega_zero_from_age3": True,
            "full_horizontal_age_invariance_leaves_only_constant_corrections_at_ages0_1_2": True,
            "full_class_has_zero_NE_jumps_from_age3_and_is_inside_round144_affine_class": True,
            "actual_target_rule_follows": False,
        },
        "normal_form_certificate": normal,
        "formula_certificate": formula,
        "direct_path_certificate": direct,
        "summary": {
            "formula_shallow_states": formula["shallow_states_checked"],
            "formula_overflow_states": formula["overflow_states_checked"],
            "formula_interior_NE_edges": formula["interior_affine_NE_edges_checked"],
            "formula_last_overflow_edges": formula["last_overflow_boundary_edges_checked"],
            "formula_nonzero_demo_spikes": formula["nonzero_demo_boundary_spikes_checked"],
            "formula_spiked_Tj_age_changes": formula[
                "spike_rule_nonzero_Tj_horizontal_age_changes"],
            "formula_full_Tj_age_invariant_squares": formula[
                "full_rule_Tj_age_invariant_squares"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_nonaffine_NE_jumps": [2, 1, 1],
            "saved_target_read": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "Ti_only_class_is_not_asserted_to_contain_or_be_contained_in_round144_class": True,
            "membership_in_round144_within_Ti_only_class_is_exactly_zero_spikes": True,
            "full_Ti_Tj_class_is_covered_by_the_old_round144_finite_obstruction": True,
            "old_round144_audit_was_not_rerun_or_relabelled_as_new": True,
            "spike_rule_is_a_formal_counterexample_not_a_natural_statistic": True,
            "no_saved_target_viability_claim_for_the_spike_rule": True,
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
