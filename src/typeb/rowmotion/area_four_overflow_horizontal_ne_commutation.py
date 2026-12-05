#!/usr/bin/env python3
"""Round 145: horizontal/vertical commutation and its numerical non-constraint.

On all shallow area-four pair paths, write W(i,j,a)=B(i,j)S(a), where S(0)
is empty and S(a)=EE(NE)^(a-1) for a>=1.  The three fixed-age motions
T_i:(i,j)->(i,j+1), T_j:(i,j)->(i+1,j), and T_g:(i,j)->(i+1,j+1) change only
B(i,j); vertical extension changes only S(a).  Hence each motion commutes with
EE birth extension and positive-age NE extension as an actual path map.

For any integer layer rule, the associated square jump identity is only a
telescoping identity.  In particular, j-independence of vertical jumps is
equivalent to vertical invariance of T_i jumps, not forced by commutation.  An
explicit positive, stable-calibrated, horizontally uniform infinite rule has
vertical jumps that do depend on j.  Thus commutation alone adds no numerical
restriction.  The main construction reads no saved target and uses no solver.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections.abc import Callable
from pathlib import Path

from typeb.rowmotion import area_four_deep_birth_barrier as adb
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向NE交换.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
DIRECT_SOURCE_MAX_ORDER = 10
MOTIONS = ("T_i", "T_j", "T_g")
State = tuple[int, int, int]
LayerRule = Callable[[int, int, int], int]


class VerificationError(ValueError):
    """A path, commutation, jump, counterexample, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_state(i: int, j: int, age: int) -> None:
    require(type(i) is int and type(j) is int and type(age) is int and
            i >= 2 and j > i and age >= 0, (i, j, age))


def order(state: State) -> int:
    i, j, age = state
    validate_state(i, j, age)
    return j + age + 1


def overflow(state: State) -> bool:
    i, _, age = state
    validate_state(*state)
    return age <= i


def vertical(state: State) -> tuple[State, str]:
    i, j, age = state
    validate_state(i, j, age)
    return (i, j, age + 1), ("EE" if age == 0 else "NE")


def horizontal(motion: str, state: State) -> State:
    require(motion in MOTIONS, motion)
    i, j, age = state
    validate_state(i, j, age)
    if motion == "T_i":
        return i, j + 1, age
    if motion == "T_j":
        require(i + 1 < j, (state, "T_j needs j>=i+2"))
        return i + 1, j, age
    return i + 1, j + 1, age


def square_coordinates(motion: str, i: int, j: int, age: int) -> dict:
    """P,U,H,HU=UH; orders and coordinates are checked without path strings."""
    p = (i, j, age)
    u, suffix = vertical(p)
    h = horizontal(motion, p)
    uh, vertical_suffix = vertical(h)
    hu = horizontal(motion, u)
    require(uh == hu and suffix == vertical_suffix, (motion, p, u, h, uh, hu))
    expected_orders = {
        "T_i": (order(p) + 1, order(p) + 1, order(p) + 2),
        "T_j": (order(p) + 1, order(p), order(p) + 1),
        "T_g": (order(p) + 1, order(p) + 1, order(p) + 2),
    }[motion]
    require((order(u), order(h), order(uh)) == expected_orders,
            (motion, p, expected_orders))
    return {"P": p, "U": u, "H": h, "end": uh, "suffix": suffix,
            "orders": [order(p), order(u), order(h), order(uh)]}


def state_list(state: State) -> list[int]:
    return list(state)


def coordinate_record(motion: str, i: int, j: int, age: int) -> dict:
    square = square_coordinates(motion, i, j, age)
    return {"motion": motion, "P_i_j_age": state_list(square["P"]),
            "U_i_j_age": state_list(square["U"]),
            "H_i_j_age": state_list(square["H"]),
            "end_i_j_age": state_list(square["end"]),
            "orders_P_U_H_end": square["orders"], "vertical_suffix": square["suffix"],
            "final_coordinates_agree": True}


def naive_layer(i: int, j: int, age: int) -> int:
    validate_state(i, j, age)
    return i + j


def demo_c(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return 0 if age <= 1 else 1


def c_correction(i: int, j: int, age: int,
                 c: Callable[[int], int] = demo_c) -> int:
    """H=c(a)*(j-i-1) in overflow and H=0 in the stable range."""
    validate_state(i, j, age)
    value = c(age)
    require(value in (0, 1) and type(value) is int, (age, value))
    return value * (j - i - 1) if age <= i else 0


def c_layer(i: int, j: int, age: int,
            c: Callable[[int], int] = demo_c) -> int:
    return i + j - c_correction(i, j, age, c)


def two_bump_full_correction(i: int, j: int, age: int) -> int:
    """Round-144 two-bump rule with zero birth correction and stable extension."""
    validate_state(i, j, age)
    return 2 - i if age == 2 else 0


def two_bump_full_layer(i: int, j: int, age: int) -> int:
    return i + j - two_bump_full_correction(i, j, age)


def evaluate(rule: LayerRule, state: State) -> int:
    value = rule(*state)
    require(type(value) is int, (state, value))
    return value


def jump_record(rule: LayerRule, motion: str, i: int, j: int, age: int) -> dict:
    """Both routes around one square and their two mixed jump differences."""
    square = square_coordinates(motion, i, j, age)
    p, u, h, end = (square[name] for name in ("P", "U", "H", "end"))
    kp, ku, kh, ke = (evaluate(rule, state) for state in (p, u, h, end))
    vertical_before = ku - kp
    vertical_after = ke - kh
    horizontal_before = kh - kp
    horizontal_after = ke - ku
    holonomy = horizontal_before + vertical_after - vertical_before - horizontal_after
    require(holonomy == 0 and
            vertical_after - vertical_before == horizontal_after - horizontal_before,
            (motion, p, kp, ku, kh, ke))
    return {"P": p, "U": u, "H": h, "end": end,
            "layers_P_U_H_end": [kp, ku, kh, ke],
            "vertical_before_after_horizontal": [vertical_before, vertical_after],
            "horizontal_before_after_vertical": [horizontal_before, horizontal_after],
            "vertical_jump_change": vertical_after - vertical_before,
            "horizontal_jump_change": horizontal_after - horizontal_before,
            "holonomy": holonomy}


def json_jump_record(record: dict) -> dict:
    return {key: (state_list(value) if key in ("P", "U", "H", "end") else value)
            for key, value in record.items()}


def c_vertical_formula(i: int, j: int, age: int,
                       c: Callable[[int], int] = demo_c) -> int:
    """Closed jump on any shallow state, including the stable boundary."""
    validate_state(i, j, age)
    if age > i:
        return 0
    y = j - i - 1
    next_c = 0 if age == i else c(age + 1)
    return (c(age) - next_c) * y


def c_overflow_layer_formula(i: int, j: int, age: int,
                             c: Callable[[int], int] = demo_c) -> int:
    validate_state(i, j, age)
    require(age <= i, (i, j, age, "overflow only"))
    return 2 * i + 1 + (1 - c(age)) * (j - i - 1)


def formula_certificate() -> dict:
    """Finite replay of arbitrary-order coordinate, jump, and counterexample formulas."""
    states = squares = positive_squares = birth_squares = 0
    by_motion = {motion: 0 for motion in MOTIONS}
    positive_by_motion = {motion: 0 for motion in MOTIONS}
    nonzero_c_vertical_change = 0
    c_positions = stable_c_positions = 0
    rules = (("naive", naive_layer), ("two_bump", two_bump_full_layer),
             ("c_demo", c_layer))
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                p = (i, j, age)
                validate_state(*p)
                require(order(p) == n, p)
                states += 1
                c_value = demo_c(age)
                correction = c_correction(i, j, age)
                layer_value = c_layer(i, j, age)
                c_positions += 1
                if age <= i:
                    y = j - i - 1
                    require(correction == c_value * y and
                            layer_value == c_overflow_layer_formula(i, j, age) ==
                            2 * i + 1 + (1 - c_value) * y >= 2 * i + 1,
                            (p, correction, layer_value))
                else:
                    stable_c_positions += 1
                    require(correction == 0 and layer_value == i + j >= 5,
                            (p, correction, layer_value))
                bump_correction = two_bump_full_correction(i, j, age)
                bump = two_bump_full_layer(i, j, age)
                expected_bump = 2 * i + j - 2 if age == 2 else i + j
                require(bump == expected_bump and bump >= 5, (p, bump))
                if age >= i + 1:
                    require(bump_correction == 0 and bump == i + j,
                            (p, "two-bump stable calibration"))
                if age <= i:
                    next_layer = c_layer(i, j, age + 1)
                    require(next_layer - layer_value == c_vertical_formula(i, j, age),
                            (p, "closed vertical jump"))
                for motion in MOTIONS:
                    if motion == "T_j" and i + 1 >= j:
                        continue
                    square_coordinates(motion, i, j, age)
                    squares += 1
                    by_motion[motion] += 1
                    if age >= 1:
                        positive_squares += 1
                        positive_by_motion[motion] += 1
                    else:
                        birth_squares += 1
                    for _, rule in rules:
                        jump_record(rule, motion, i, j, age)
                    changed = jump_record(c_layer, motion, i, j, age)
                    if motion == "T_i" and age >= 1 and changed["vertical_jump_change"] != 0:
                        nonzero_c_vertical_change += 1
                    bump_changed = jump_record(two_bump_full_layer, motion, i, j, age)
                    if motion == "T_i":
                        require(bump_changed["vertical_jump_change"] == 0 and
                                bump_changed["horizontal_jump_change"] == 0,
                                (p, "two-bump NE-invariant horizontal jump"))
    require(states == 32509 and stable_c_positions > 0 and c_positions == states,
            (states, stable_c_positions))
    require((squares, positive_squares, birth_squares) == (95874, 90972, 4902),
            (squares, positive_squares, birth_squares))
    require(by_motion == {"T_i": 32509, "T_j": 30856, "T_g": 32509}, by_motion)
    require(positive_by_motion == {"T_i": 30856, "T_j": 29260, "T_g": 30856},
            positive_by_motion)
    require(nonzero_c_vertical_change > 0, nonzero_c_vertical_change)
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "shallow_states_checked": states,
        "commuting_squares_checked": squares,
        "positive_NE_squares_checked": positive_squares,
        "birth_EE_squares_checked": birth_squares,
        "squares_by_motion": by_motion,
        "positive_squares_by_motion": positive_by_motion,
        "layer_rules_replayed_on_every_square": [name for name, _ in rules],
        "all_three_rule_holonomies_are_zero": True,
        "c_rule_positions_checked": c_positions,
        "c_rule_stable_positions_checked": stable_c_positions,
        "c_rule_positive_and_stable_calibrated_in_every_check": True,
        "c_rule_nonzero_T_i_vertical_jump_changes": nonzero_c_vertical_change,
        "two_bump_T_i_horizontal_jump_is_NE_invariant_in_every_check": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    """Replay actual words, area cells, and root-filter partitions through order 12."""
    paths: dict[State, dict] = {}
    for n in range(3, DIRECT_MAX_ORDER + 1):
        census = asow.pair_census(n, direct=True, include_records=True)
        for record in census["records"]:
            state = (record["pair_i"], record["pair_j"], record["age"])
            require(state not in paths and order(state) == n, state)
            paths[state] = record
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
                    require(all(state in paths for state in states), (motion, states))
                    wp, wu, wh, we = (paths[state]["path_word"] for state in states)
                    suffix = square["suffix"]
                    require(wu == wp + suffix and we == wh + suffix and
                            we == paths[horizontal(motion, square["U"])]["path_word"],
                            (motion, p, wp, wu, wh, we))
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
    require(set(examples) == set(MOTIONS), examples)
    require(sum(counts.values()) == 224 and (positive, birth) == (147, 77),
            (counts, positive, birth))
    require(counts == {"T_i": 84, "T_j": 56, "T_g": 84}, counts)
    counterexample = jump_record(c_layer, "T_i", 2, 4, 1)
    require(counterexample["layers_P_U_H_end"] == [6, 5, 7, 5] and
            counterexample["vertical_before_after_horizontal"] == [-1, -2] and
            counterexample["horizontal_before_after_vertical"] == [1, 0],
            counterexample)
    examples["T_i"]["c_demo_jump_record"] = json_jump_record(counterexample)
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "square_source_orders": [3, DIRECT_SOURCE_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_commuting_squares_checked": sum(counts.values()),
        "actual_positive_NE_squares_checked": positive,
        "actual_birth_EE_squares_checked": birth,
        "actual_squares_by_motion": counts,
        "same_final_word_and_area_cells": True,
        "path_area_cells_area_and_partition_inverse_checked": True,
        "examples": examples,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def counterexample_certificate() -> dict:
    """Closed formulas for the positive, calibrated, horizontally uniform c-family."""
    positions = overflow_positions = stable_positions = nonzero_vertical_changes = 0
    for i in range(2, 31):
        for j in range(i + 1, i + 9):
            for age in range(0, i + 4):
                state = (i, j, age)
                k = c_layer(i, j, age)
                h = c_correction(i, j, age)
                positions += 1
                require(k >= 1, (state, k))
                if age <= i:
                    overflow_positions += 1
                    y = j - i - 1
                    require(h == demo_c(age) * y and
                            k == 2 * i + 1 + (1 - demo_c(age)) * y,
                            (state, h, k))
                    require(c_layer(i, j, age + 1) - k == c_vertical_formula(i, j, age),
                            (state, "vertical formula"))
                else:
                    stable_positions += 1
                    require((h, k) == (0, i + j), (state, h, k))
                for motion in MOTIONS:
                    if motion == "T_j" and i + 1 >= j:
                        continue
                    record = jump_record(c_layer, motion, i, j, age)
                    if motion == "T_i" and age >= 1:
                        nonzero_vertical_changes += record["vertical_jump_change"] != 0
                    if all(overflow(s) for s in (record["P"], record["H"])):
                        expected = {"T_i": 1 - demo_c(age),
                                    "T_j": 1 + demo_c(age), "T_g": 2}[motion]
                        require(record["horizontal_before_after_vertical"][0] == expected,
                                (state, motion, record))
    example = json_jump_record(jump_record(c_layer, "T_i", 2, 4, 1))
    require(example["layers_P_U_H_end"] == [6, 5, 7, 5] and
            example["vertical_jump_change"] == example["horizontal_jump_change"] == -1,
            example)
    deep = adb.horizontal_pair_lift(3, 2, 3)
    shallow = asf.cross_pair_target(4, 2, 3)
    require(sum(deep) == 13 and sum(shallow) == 12 and deep != shallow,
            (deep, shallow))
    return {
        "family": "H_c(i,j,a)=c(a)*(j-i-1) for a<=i; H_c=0 for a>=i+1; c(a) in {0,1}",
        "demo_c": "c(0)=c(1)=0; c(a)=1 for every a>=2",
        "overflow_layer": "k=2*i+1+(1-c(a))*(j-i-1)>=2*i+1",
        "stable_layer": "k=i+j",
        "overflow_horizontal_jumps": {"T_i": "1-c(a)", "T_j": "1+c(a)", "T_g": "2"},
        "vertical_jump": (
            "0 if a>i; (c(a)-c(a+1))*(j-i-1) if a<i; "
            "c(a)*(j-i-1) if a=i"
        ),
        "positions_checked": positions,
        "overflow_positions_checked": overflow_positions,
        "stable_positions_checked": stable_positions,
        "nonzero_T_i_vertical_jump_changes_checked": nonzero_vertical_changes,
        "counterexample_T_i_at_i2_j4_age1": example,
        "vertical_jump_depends_on_j": True,
        "horizontal_T_i_jump_is_pair_independent_at_fixed_age": True,
        "all_layers_positive_and_stable_calibration_holds": True,
        "commutation_still_holds_for_every_square": True,
        "deep_horizontal_pair_lift_example": {
            "input_order_i_j": [3, 2, 3], "deep_partition": list(deep),
            "shallow_birth_partition": list(shallow),
            "deep_size": sum(deep), "shallow_size": sum(shallow),
            "these_are_different_objects_and_operations": True,
        },
        "not_a_naturalness_or_saved_target_claim": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    formula = formula_certificate()
    direct = direct_path_certificate()
    counterexample = counterexample_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-horizontal-NE-commutation-round145-v1",
            "round": 145, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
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
                "horizontal jump is invariant under vertical extension"
            ),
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
        "formula_certificate": formula,
        "direct_path_certificate": direct,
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
