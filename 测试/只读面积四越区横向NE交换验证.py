#!/usr/bin/env python3
"""Standard-library independent replay of the round-145 witness.

No project module or saved-target file is read.  Shallow words, path ideals,
root-filter partitions, all coordinate squares, layer jumps and the explicit
positive stable-calibrated counterexample are independently reconstructed.
The saved witness is rebuilt both field by field and byte for byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向NE交换.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
DIRECT_SOURCE_MAX_ORDER = 10
MOTIONS = ("T_i", "T_j", "T_g")


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def birth_prefix(i: int) -> str:
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def birth_word(i: int, j: int) -> str:
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    birth = birth_word(i, j)
    return birth if age == 0 else birth + "EE" + "NE" * (age - 1)


def pair_cells(i: int, j: int) -> set[tuple[int, int]]:
    return {(0, 1), (1, 2), (i, i + 1), (j, j + 1)}


def path_cells(word: str) -> set[tuple[int, int]]:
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


def root_poset_cells(n: int) -> set[tuple[int, int]]:
    return {(i, j) for i in range(2 * n) for j in range(2 * n)
            if i < j and i + j <= 2 * n - 1}


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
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


def word_from_ideal(n: int, ideal: set[tuple[int, int]]) -> str:
    word = []
    x = y = previous = 0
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


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    root_filter = {(a, 2 * n - 1 - b) for a, b in shifted}
    triangular = root_poset_cells(n)
    require(root_filter <= triangular, (n, partition))
    word = word_from_ideal(n, triangular - root_filter)
    require(root_filter_partition(n, word) == partition, (n, partition, word))
    return word


def expected_pair_partition(n: int, i: int, j: int) -> tuple[int, ...]:
    order_n = n - 1
    staircase = tuple(range(2 * order_n - 1, 0, -2))
    losses = [0] * order_n
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    tail = tuple(part - loss for part, loss in zip(staircase, losses) if part - loss > 0)
    return (2 * n - 2,) + tail


def validate_state(i: int, j: int, age: int) -> None:
    require(type(i) is int and type(j) is int and type(age) is int and
            i >= 2 and j > i and age >= 0, (i, j, age))


def order(state: tuple[int, int, int]) -> int:
    validate_state(*state)
    return state[1] + state[2] + 1


def is_overflow(state: tuple[int, int, int]) -> bool:
    validate_state(*state)
    return state[2] <= state[0]


def vertical(state: tuple[int, int, int]) -> tuple[tuple[int, int, int], str]:
    i, j, age = state
    validate_state(i, j, age)
    return (i, j, age + 1), ("EE" if age == 0 else "NE")


def horizontal(motion: str, state: tuple[int, int, int]) -> tuple[int, int, int]:
    i, j, age = state
    validate_state(i, j, age)
    if motion == "T_i":
        return i, j + 1, age
    if motion == "T_j":
        require(i + 1 < j, state)
        return i + 1, j, age
    require(motion == "T_g", motion)
    return i + 1, j + 1, age


def square_coordinates(motion: str, i: int, j: int, age: int) -> dict:
    p = (i, j, age)
    u, suffix = vertical(p)
    h = horizontal(motion, p)
    uh, other_suffix = vertical(h)
    hu = horizontal(motion, u)
    require(uh == hu and suffix == other_suffix, (motion, p))
    expected = {"T_i": (order(p) + 1, order(p) + 1, order(p) + 2),
                "T_j": (order(p) + 1, order(p), order(p) + 1),
                "T_g": (order(p) + 1, order(p) + 1, order(p) + 2)}[motion]
    require((order(u), order(h), order(uh)) == expected, (motion, p))
    return {"P": p, "U": u, "H": h, "end": uh, "suffix": suffix,
            "orders": [order(p), order(u), order(h), order(uh)]}


def coordinate_record(motion: str, i: int, j: int, age: int) -> dict:
    square = square_coordinates(motion, i, j, age)
    return {"motion": motion, "P_i_j_age": list(square["P"]),
            "U_i_j_age": list(square["U"]), "H_i_j_age": list(square["H"]),
            "end_i_j_age": list(square["end"]),
            "orders_P_U_H_end": square["orders"], "vertical_suffix": square["suffix"],
            "final_coordinates_agree": True}


def naive_layer(i: int, j: int, age: int) -> int:
    validate_state(i, j, age)
    return i + j


def demo_c(age: int) -> int:
    return 0 if age <= 1 else 1


def c_correction(i: int, j: int, age: int) -> int:
    validate_state(i, j, age)
    return demo_c(age) * (j - i - 1) if age <= i else 0


def c_layer(i: int, j: int, age: int) -> int:
    return i + j - c_correction(i, j, age)


def two_bump_full_correction(i: int, j: int, age: int) -> int:
    validate_state(i, j, age)
    return 2 - i if age == 2 else 0


def two_bump_full_layer(i: int, j: int, age: int) -> int:
    return i + j - two_bump_full_correction(i, j, age)


def jump_record(rule, motion: str, i: int, j: int, age: int) -> dict:
    square = square_coordinates(motion, i, j, age)
    p, u, h, end = (square[name] for name in ("P", "U", "H", "end"))
    kp, ku, kh, ke = (rule(*state) for state in (p, u, h, end))
    vb, va = ku - kp, ke - kh
    hb, ha = kh - kp, ke - ku
    holonomy = hb + va - vb - ha
    require(holonomy == 0 and va - vb == ha - hb, (motion, p))
    return {"P": p, "U": u, "H": h, "end": end,
            "layers_P_U_H_end": [kp, ku, kh, ke],
            "vertical_before_after_horizontal": [vb, va],
            "horizontal_before_after_vertical": [hb, ha],
            "vertical_jump_change": va - vb, "horizontal_jump_change": ha - hb,
            "holonomy": holonomy}


def json_jump_record(record: dict) -> dict:
    return {key: (list(value) if key in ("P", "U", "H", "end") else value)
            for key, value in record.items()}


def c_vertical_formula(i: int, j: int, age: int) -> int:
    if age > i:
        return 0
    y = j - i - 1
    next_c = 0 if age == i else demo_c(age + 1)
    return (demo_c(age) - next_c) * y


def formula_certificate() -> dict:
    states = squares = positive_squares = birth_squares = 0
    by_motion = {motion: 0 for motion in MOTIONS}
    positive_by_motion = {motion: 0 for motion in MOTIONS}
    nonzero = stable = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                p = (i, j, age)
                states += 1
                c = demo_c(age)
                h = c_correction(i, j, age)
                k = c_layer(i, j, age)
                if age <= i:
                    y = j - i - 1
                    require(h == c * y and k == 2 * i + 1 + (1 - c) * y >= 2 * i + 1,
                            (p, h, k))
                    require(c_layer(i, j, age + 1) - k == c_vertical_formula(i, j, age), p)
                else:
                    stable += 1
                    require((h, k) == (0, i + j), p)
                bump = two_bump_full_layer(i, j, age)
                require(bump == (2 * i + j - 2 if age == 2 else i + j) and bump >= 5, p)
                if age >= i + 1:
                    require(two_bump_full_correction(i, j, age) == 0 and bump == i + j, p)
                for motion in MOTIONS:
                    if motion == "T_j" and i + 1 >= j:
                        continue
                    square_coordinates(motion, i, j, age)
                    squares += 1
                    by_motion[motion] += 1
                    positive_squares += age >= 1
                    birth_squares += age == 0
                    positive_by_motion[motion] += age >= 1
                    for rule in (naive_layer, two_bump_full_layer, c_layer):
                        jump_record(rule, motion, i, j, age)
                    changed = jump_record(c_layer, motion, i, j, age)
                    if motion == "T_i" and age >= 1 and changed["vertical_jump_change"] != 0:
                        nonzero += 1
                    if motion == "T_i":
                        other = jump_record(two_bump_full_layer, motion, i, j, age)
                        require(other["vertical_jump_change"] == other["horizontal_jump_change"] == 0,
                                p)
    require((states, squares, positive_squares, birth_squares, stable) ==
            (32509, 95874, 90972, 4902, 14238),
            (states, squares, positive_squares, birth_squares, stable))
    require(by_motion == {"T_i": 32509, "T_j": 30856, "T_g": 32509}, by_motion)
    require(positive_by_motion == {"T_i": 30856, "T_j": 29260, "T_g": 30856},
            positive_by_motion)
    require(nonzero == 2380, nonzero)
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "shallow_states_checked": states, "commuting_squares_checked": squares,
        "positive_NE_squares_checked": positive_squares,
        "birth_EE_squares_checked": birth_squares,
        "squares_by_motion": by_motion, "positive_squares_by_motion": positive_by_motion,
        "layer_rules_replayed_on_every_square": ["naive", "two_bump", "c_demo"],
        "all_three_rule_holonomies_are_zero": True,
        "c_rule_positions_checked": states, "c_rule_stable_positions_checked": stable,
        "c_rule_positive_and_stable_calibrated_in_every_check": True,
        "c_rule_nonzero_T_i_vertical_jump_changes": nonzero,
        "two_bump_T_i_horizontal_jump_is_NE_invariant_in_every_check": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    paths = {}
    for n in range(3, DIRECT_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = (i, j, age)
                word = shallow_pair_word(i, j, age)
                cells = path_cells(word)
                partition = root_filter_partition(n, word)
                require(len(word) == 2 * n and cells == pair_cells(i, j) and len(cells) == 4 and
                        partition == expected_pair_partition(n, i, j) and
                        path_from_partition(n, partition) == word, (n, state, word, partition))
                paths[state] = {"pair_i": i, "pair_j": j, "age": age, "path_word": word,
                                "area_cells": [list(cell) for cell in sorted(cells)]}
    require(len(paths) == 165, len(paths))
    counts = {motion: 0 for motion in MOTIONS}
    positive = birth = 0
    examples = {}
    wanted = {("T_i", (2, 4, 1)), ("T_j", (2, 4, 1)), ("T_g", (2, 3, 0))}
    for n in range(3, DIRECT_SOURCE_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                p = (i, j, age)
                for motion in MOTIONS:
                    if motion == "T_j" and i + 1 >= j:
                        continue
                    square = square_coordinates(motion, i, j, age)
                    states = [square[name] for name in ("P", "U", "H", "end")]
                    wp, wu, wh, we = (paths[state]["path_word"] for state in states)
                    require(wu == wp + square["suffix"] and we == wh + square["suffix"] and
                            we == paths[horizontal(motion, square["U"])]["path_word"],
                            (motion, p))
                    counts[motion] += 1
                    positive += age >= 1
                    birth += age == 0
                    if (motion, p) in wanted:
                        examples[motion] = {
                            **coordinate_record(motion, i, j, age),
                            "words_P_U_H_end": [wp, wu, wh, we],
                            "area_cells_P_H_end": [paths[state]["area_cells"]
                                                   for state in (p, square["H"], square["end"])],
                            "area_four_and_partition_inverse_prevalidated": True,
                        }
    require(counts == {"T_i": 84, "T_j": 56, "T_g": 84} and
            (positive, birth) == (147, 77), (counts, positive, birth))
    counterexample = jump_record(c_layer, "T_i", 2, 4, 1)
    require(counterexample["layers_P_U_H_end"] == [6, 5, 7, 5] and
            counterexample["vertical_before_after_horizontal"] == [-1, -2] and
            counterexample["horizontal_before_after_vertical"] == [1, 0], counterexample)
    examples["T_i"]["c_demo_jump_record"] = json_jump_record(counterexample)
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "square_source_orders": [3, DIRECT_SOURCE_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_commuting_squares_checked": sum(counts.values()),
        "actual_positive_NE_squares_checked": positive,
        "actual_birth_EE_squares_checked": birth,
        "actual_squares_by_motion": counts, "same_final_word_and_area_cells": True,
        "path_area_cells_area_and_partition_inverse_checked": True,
        "examples": examples, "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def counterexample_certificate() -> dict:
    positions = overflow_positions = stable_positions = nonzero = 0
    for i in range(2, 31):
        for j in range(i + 1, i + 9):
            for age in range(i + 4):
                state = (i, j, age)
                k, h = c_layer(i, j, age), c_correction(i, j, age)
                positions += 1
                require(k >= 1, state)
                if age <= i:
                    overflow_positions += 1
                    y = j - i - 1
                    require(h == demo_c(age) * y and
                            k == 2 * i + 1 + (1 - demo_c(age)) * y, state)
                    require(c_layer(i, j, age + 1) - k == c_vertical_formula(i, j, age), state)
                else:
                    stable_positions += 1
                    require((h, k) == (0, i + j), state)
                for motion in MOTIONS:
                    if motion == "T_j" and i + 1 >= j:
                        continue
                    record = jump_record(c_layer, motion, i, j, age)
                    if motion == "T_i" and age >= 1:
                        nonzero += record["vertical_jump_change"] != 0
                    if all(is_overflow(s) for s in (record["P"], record["H"])):
                        expected = {"T_i": 1 - demo_c(age), "T_j": 1 + demo_c(age),
                                    "T_g": 2}[motion]
                        require(record["horizontal_before_after_vertical"][0] == expected,
                                (state, motion))
    example = json_jump_record(jump_record(c_layer, "T_i", 2, 4, 1))
    deep = (6, 4, 2, 1)
    shallow = expected_pair_partition(4, 2, 3)
    require(sum(deep) == 13 and shallow == (6, 4, 2) and sum(shallow) == 12,
            (deep, shallow))
    return {
        "family": "H_c(i,j,a)=c(a)*(j-i-1) for a<=i; H_c=0 for a>=i+1; c(a) in {0,1}",
        "demo_c": "c(0)=c(1)=0; c(a)=1 for every a>=2",
        "overflow_layer": "k=2*i+1+(1-c(a))*(j-i-1)>=2*i+1",
        "stable_layer": "k=i+j",
        "overflow_horizontal_jumps": {"T_i": "1-c(a)", "T_j": "1+c(a)", "T_g": "2"},
        "vertical_jump": ("0 if a>i; (c(a)-c(a+1))*(j-i-1) if a<i; "
                          "c(a)*(j-i-1) if a=i"),
        "positions_checked": positions, "overflow_positions_checked": overflow_positions,
        "stable_positions_checked": stable_positions,
        "nonzero_T_i_vertical_jump_changes_checked": nonzero,
        "counterexample_T_i_at_i2_j4_age1": example,
        "vertical_jump_depends_on_j": True,
        "horizontal_T_i_jump_is_pair_independent_at_fixed_age": True,
        "all_layers_positive_and_stable_calibration_holds": True,
        "commutation_still_holds_for_every_square": True,
        "deep_horizontal_pair_lift_example": {
            "input_order_i_j": [3, 2, 3], "deep_partition": list(deep),
            "shallow_birth_partition": list(shallow), "deep_size": sum(deep),
            "shallow_size": sum(shallow), "these_are_different_objects_and_operations": True,
        },
        "not_a_naturalness_or_saved_target_claim": True, "saved_target_read": False,
    }


def build_analysis() -> dict:
    formula = formula_certificate()
    direct = direct_path_certificate()
    counterexample = counterexample_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-horizontal-NE-commutation-round145-v1",
            "round": 145, "date": "2026-12-05",
            "construction_reads_target_coefficients": False, "target_file_read": False,
            "saved_target_compared": False, "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "arbitrary_order_actual_path_commutation_proved": True,
            "jump_identity_is_automatic_for_every_integer_rule": True,
            "vertical_j_independence_is_an_extra_symmetry_not_a_consequence": True,
            "positive_stable_calibrated_uniform_counterexample_constructed": True,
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
            "word_factorization": "W(i,j,a)=B(i,j)S(a); S(0)=empty, S(a)=EE(NE)^(a-1) for a>=1",
            "vertical": "U(i,j,a)=(i,j,a+1), suffix EE at age0 and NE at positive age",
            "T_i": "(n,i,j,a)->(n+1,i,j+1,a)",
            "T_j": "(n,i,j,a)->(n,i+1,j,a), requiring i+1<j",
            "T_g": "(n,i,j,a)->(n+1,i+1,j+1,a)",
            "jump_identity": "V(HP)-V(P)=h(UP)-h(P)",
            "j_independence_equivalence": (
                "T_i vertical jumps are independent of j exactly when the T_i "
                "horizontal jump is invariant under vertical extension"),
            "deep_horizontal_pair_lift": "round-112 area-three base lift; not a shallow T_i/T_j/T_g motion",
        },
        "arbitrary_order_theorems": {
            "EE_and_NE_extension_commute_with_all_three_horizontal_motions": True,
            "both_routes_have_the_same_actual_final_word_order_and_area_cells": True,
            "commutation_adds_no_layer_equation_beyond_telescoping": True,
            "round144_j_independent_NE_jump_is_NE_invariance_of_T_i_jump": True,
            "horizontal_pair_independence_at_fixed_age_does_not_force_j_independent_vertical_jump": True,
            "explicit_c_family_is_infinite_positive_and_stable_calibrated": True,
            "actual_target_rule_follows": False,
        },
        "formula_certificate": formula, "direct_path_certificate": direct,
        "counterexample_certificate": counterexample,
        "summary": {
            "formula_shallow_states": formula["shallow_states_checked"],
            "formula_commuting_squares": formula["commuting_squares_checked"],
            "formula_positive_NE_squares": formula["positive_NE_squares_checked"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_actual_commuting_squares": direct["actual_commuting_squares_checked"],
            "direct_positive_NE_squares": direct["actual_positive_NE_squares_checked"],
            "counterexample_positions": counterexample["positions_checked"],
            "counterexample_nonzero_vertical_changes": counterexample[
                "nonzero_T_i_vertical_jump_changes_checked"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "path_commutation_is_not_statistic_invariance": True,
            "zero_square_holonomy_is_not_a_new_numerical_constraint": True,
            "finite_replay_ranges_are_not_theorem_bounds": True,
            "counterexample_is_a_formal_rule_not_a_natural_statistic": True,
            "no_saved_target_audit_was_needed_for_this_target_free_obstruction": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def main() -> None:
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
