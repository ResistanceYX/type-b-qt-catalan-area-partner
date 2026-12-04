#!/usr/bin/env python3
"""Round 125: arbitrary register--age functions and translated orbits.

For an overflow pair (i,j), write a=n-j-1 and choose x=i, x=j, or x=j-i.
The rule class is now k=i+j-H(x,a), with a completely arbitrary integer-valued
function H(x,a).  No age-polynomial degree or finite-difference restriction is
assumed.  The main construction reads no saved target: it replays actual paths,
register-age translations, and Newton interpolation of finite age tables.

A separate finite audit proves that all three arbitrary-function classes fail
against the saved residual capacities.  The i and j obstructions use only ages
0,1 (and one age-two value at order six).  For gap=j-i, four remaining paths at
order eight contain exactly two layer-seven paths; their gap/age-preserving
translates force two layer-nine paths at order nine, whose residual capacity is
zero.  An explicit degree-three completion through order eight is retained.
The audit uses no solver and identifies no actual individual target assignment.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from math import comb
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区任意年龄函数.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 100
DIRECT_MAX_ORDER = 12
REGISTERS = ("i", "j", "gap")
AgeTable = dict[tuple[int, int], int]


class VerificationError(ValueError):
    """A path, translation, interpolation, audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def validate_pair(i: int, j: int) -> None:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def validate_register(register: str) -> None:
    require(register in REGISTERS, register)


def register_value(register: str, i: int, j: int) -> int:
    return aors.register_value(register, i, j)


def validate_age_table(values: AgeTable) -> None:
    require(type(values) is dict, values)
    for key, value in values.items():
        require(type(key) is tuple and len(key) == 2 and
                all(type(item) is int for item in key) and key[1] >= 0 and
                type(value) is int, (key, value))


def age_function_layer(n: int, i: int, j: int, register: str,
                       values: AgeTable) -> int:
    """Evaluate k=i+j-H(x,a) for one arbitrary supplied age table."""
    row = aors.overflow_coordinates(n, i, j)
    x = register_value(register, i, j)
    key = (x, row["age"])
    validate_age_table(values)
    require(key in values, (n, i, j, register, key))
    return i + j - values[key]


def newton_coefficients(samples: list[int]) -> list[int]:
    """Forward-difference coefficients in the integer-valued binomial basis."""
    require(type(samples) is list and samples and
            all(type(value) is int for value in samples), samples)
    row = list(samples)
    coefficients = []
    while row:
        coefficients.append(row[0])
        row = [right - left for left, right in zip(row, row[1:])]
    return coefficients


def integer_valued_polynomial_value(coefficients: list[int], age: int) -> int:
    require(type(coefficients) is list and coefficients and
            all(type(value) is int for value in coefficients), coefficients)
    require(type(age) is int and age >= 0, age)
    return sum(coefficient * comb(age, degree)
               for degree, coefficient in enumerate(coefficients))


def interpolation_certificate() -> dict:
    """Target-free finite replay of the arbitrary-order Newton identity."""
    sample_sets = {"nonlinear_demo": [5, -2, 7, 7, 11],
                   "alternating_demo": [3, 4, 1, 8, -3, 0]}
    rows = []
    for name, samples in sample_sets.items():
        coefficients = newton_coefficients(samples)
        evaluations = [integer_valued_polynomial_value(coefficients, age)
                       for age in range(len(samples))]
        require(evaluations == samples, (name, samples, coefficients, evaluations))
        rows.append({"name": name, "samples_age_zero_upward": samples,
                     "newton_coefficients": coefficients,
                     "evaluations": evaluations,
                     "degree_at_most": len(samples) - 1})
    return {
        "identity": "H(a)=sum_(r=0)^d Delta^r H(0) binomial(a,r) for a=0,...,d",
        "finite_arbitrary_integer_age_tables_have_integer_valued_polynomial_interpolants": True,
        "finite_replay_is_not_the_algebraic_proof": True,
        "examples": rows, "saved_target_read": False,
    }


def translation_coordinates(register: str, n: int, i: int, j: int) -> dict:
    """One actual-coordinate translation preserving the chosen (register,age)."""
    validate_register(register)
    start = aors.overflow_coordinates(n, i, j)
    if register == "i":
        end_n, end_i, end_j, shift = n + 1, i, j + 1, 1
        motion = "(n,i,j)->(n+1,i,j+1)"
    elif register == "gap":
        end_n, end_i, end_j, shift = n + 1, i + 1, j + 1, 2
        motion = "(n,i,j)->(n+1,i+1,j+1)"
    else:
        require(i + 1 < j, (n, i, j, "no same-order j-register successor"))
        end_n, end_i, end_j, shift = n, i + 1, j, 1
        motion = "(n,i,j)->(n,i+1,j)"
    end = aors.overflow_coordinates(end_n, end_i, end_j)
    x = register_value(register, i, j)
    require(end["age"] == start["age"] and
            register_value(register, end_i, end_j) == x and
            end["naive_layer"] == start["naive_layer"] + shift,
            (register, start, end))
    return {
        "register": register, "coordinate_motion": motion,
        "start_n": n, "start_i": i, "start_j": j,
        "end_n": end_n, "end_i": end_i, "end_j": end_j,
        "register_value": x, "age": start["age"],
        "start_naive_layer": start["naive_layer"],
        "end_naive_layer": end["naive_layer"],
        "candidate_layer_shift": shift,
        "arbitrary_H_value_shared": True,
    }


def translation_records(n: int, register: str, *, direct: bool = False) -> list[dict]:
    validate_order(n)
    validate_register(register)
    records = []
    for row in aors.overflow_records(n, direct=direct):
        i, j = row["pair_i"], row["pair_j"]
        if register == "j" and i + 1 >= j:
            continue
        record = translation_coordinates(register, n, i, j)
        if direct:
            start_word = row["path_word"]
            end_word = asow.shallow_pair_word(record["end_i"], record["end_j"],
                                              record["age"])
            end_n = record["end_n"]
            gsp.validate_word(end_n, end_word)
            partition = asf.cross_pair_target(end_n, record["end_i"], record["end_j"])
            cells = asow.pair_cells(record["end_i"], record["end_j"])
            require(research.area(start_word) == research.area(end_word) == 4 and
                    research.path_cells(end_word) == cells and
                    gsp.path_from_partition(end_n, partition) == end_word and
                    gsp.root_filter_partition(end_n, end_word) == partition,
                    (register, record, start_word, end_word))
            decoded = adrg.decode_word(end_word)
            require(decoded["kind"] == "shallow_pair" and
                    (decoded["pair_i"], decoded["pair_j"]) ==
                    (record["end_i"], record["end_j"]) and
                    not decoded["in_stable_range"], (record, decoded))
            record.update({"start_word": start_word, "end_word": end_word})
        records.append(record)
    return records


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def translation_order_certificate(n: int, *, direct: bool = False) -> dict:
    rows = {register: translation_records(n, register, direct=direct)
            for register in REGISTERS}
    counts = {register: len(records) for register, records in rows.items()}
    shifts = {register: sorted({row["candidate_layer_shift"] for row in records})
              for register, records in rows.items()}
    require(shifts == {"i": [1], "j": [1] if rows["j"] else [], "gap": [2]},
            (n, shifts))
    result = {
        "n": n, "translation_counts": counts,
        "candidate_layer_shifts": shifts,
        "total_translations": sum(counts.values()),
        "direct_actual_paths_checked": direct,
        "saved_target_read": False,
    }
    if direct:
        result["records"] = [row for register in REGISTERS for row in rows[register]]
    return result


def translation_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "translation_counts", "candidate_layer_shifts", "total_translations")}


def build_analysis() -> dict:
    """Build only target-free path, translation, and interpolation data."""
    formula = [aors.formula_order_certificate(n)
               for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [aors.direct_order_certificate(n)
              for n in range(4, DIRECT_MAX_ORDER + 1)]
    formula_translations = [translation_order_certificate(n)
                            for n in range(4, FORMULA_MAX_ORDER)]
    direct_translations = [translation_order_certificate(n, direct=True)
                           for n in range(4, DIRECT_MAX_ORDER)]
    for formula_row, direct_row in zip(formula_translations, direct_translations):
        require(translation_signature(formula_row) == translation_signature(direct_row),
                (direct_row["n"], "formula/direct translation census"))
    formula_positions = sum(row["overflow_pair_count"] for row in formula)
    direct_positions = sum(row["overflow_pair_count"] for row in direct)
    require((formula_positions, direct_positions) == (84281, 131),
            (formula_positions, direct_positions))
    translation_totals = {
        register: sum(row["translation_counts"][register]
                      for row in formula_translations)
        for register in REGISTERS
    }
    direct_translation_totals = {
        register: sum(row["translation_counts"][register]
                      for row in direct_translations)
        for register in REGISTERS
    }
    require(translation_totals == {"i": 81784, "j": 79337, "gap": 81784},
            translation_totals)
    require(direct_translation_totals == {"i": 98, "j": 71, "gap": 98},
            direct_translation_totals)
    interpolation = interpolation_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-arbitrary-age-round125-v1",
            "round": 125, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "arbitrary_register_age_function_class_defined": True,
            "register_age_translation_shifts_proved": True,
            "finite_age_table_newton_interpolation_proved": True,
            "finite_saved_target_falsifications_in_main_witness": False,
            "arbitrary_age_rule_constructed": False,
            "general_multi_register_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_position_orders": [4, FORMULA_MAX_ORDER],
            "formula_translation_start_orders": [4, FORMULA_MAX_ORDER - 1],
            "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
            "direct_translation_start_orders": [4, DIRECT_MAX_ORDER - 1],
            "main_build_has_no_saved_target_audit": True,
            "finite_path_replay_is_not_the_arbitrary_order_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1",
            "internal_registers": {"i": "i", "j": "j", "gap": "j-i"},
            "arbitrary_age_rule": "k=i+j-H(x,a), H(x,a) an arbitrary integer for every x,a",
            "i_translation": "(n,i,j)->(n+1,i,j+1), same (i,a), k increases by 1",
            "j_translation": "(n,i,j)->(n,i+1,j), same (j,a), k increases by 1",
            "gap_translation": "(n,i,j)->(n+1,i+1,j+1), same (j-i,a), k increases by 2",
            "newton_interpolation": "H(a)=sum_r Delta^r H(0) binomial(a,r) on every finite initial age table",
        },
        "arbitrary_order_theorems": {
            "each_translation_preserves_the_selected_register_and_age": True,
            "i_and_j_successor_layers_increase_by_one": True,
            "gap_successor_layers_increase_by_two": True,
            "translations_hold_without_any_polynomial_or_difference_assumption": True,
            "every_finite_integer_age_table_has_an_integer_valued_polynomial_interpolant": True,
            "finite_difference_degree_is_not_an_extra_restriction_on_a_finite_age_window": True,
            "actual_target_assignment_follows": False,
        },
        "interpolation_certificate": interpolation,
        "formula_orders": formula,
        "direct_orders": direct,
        "formula_translation_orders": formula_translations,
        "direct_translation_orders": direct_translations,
        "summary": {
            "formula_orders": len(formula),
            "formula_overflow_positions": formula_positions,
            "direct_orders": len(direct),
            "direct_overflow_paths": direct_positions,
            "formula_translation_orders": len(formula_translations),
            "formula_register_age_translations": translation_totals,
            "formula_total_translations": sum(translation_totals.values()),
            "direct_translation_orders": len(direct_translations),
            "direct_register_age_translations": direct_translation_totals,
            "direct_total_translations": sum(direct_translation_totals.values()),
            "arbitrary_age_functions_include_every_polynomial_degree": True,
            "finite_table_interpolation_proved": True,
            "saved_target_falsifications_in_main_witness": False,
            "general_multi_register_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def assignment_rows(n: int, register: str, values: AgeTable) -> list[dict]:
    rows = []
    for row in aors.overflow_records(n, direct=True):
        i, j = row["pair_i"], row["pair_j"]
        layer = age_function_layer(n, i, j, register, values)
        rows.append({
            "n": n, "pair_i": i, "pair_j": j, "age": row["age"],
            "register": register,
            "register_value": register_value(register, i, j),
            "H_value": i + j - layer, "forced_layer": layer,
            "path_word": row["path_word"],
        })
    return rows


def layer_distribution(rows: list[dict]) -> Counter[int]:
    return Counter(row["forced_layer"] for row in rows)


def layer_rows(n: int, register: str, pairs: list[tuple[int, int]],
               values: AgeTable) -> list[dict]:
    rows = []
    for i, j in pairs:
        coordinates = aors.overflow_coordinates(n, i, j)
        layer = age_function_layer(n, i, j, register, values)
        rows.append({**coordinates, "register": register,
                     "register_value": register_value(register, i, j),
                     "H_value": i + j - layer, "forced_layer": layer,
                     "path_word": asow.shallow_pair_word(i, j, coordinates["age"])})
    return rows


def explicit_values(register: str, branch: str = "") -> AgeTable:
    """Explicit finite completions used only in the isolated target audit."""
    validate_register(register)
    if register == "i":
        require(branch in ("A", "B"), branch)
        if branch == "A":
            return {(2, 0): 2, (2, 1): 1, (2, 2): 0,
                    (3, 0): 2, (3, 1): 0, (4, 0): 3}
        return {(2, 0): 2, (2, 1): 0, (2, 2): -2,
                (3, 0): 3, (3, 1): 1, (4, 0): 4}
    if register == "j":
        require(not branch, branch)
        return {(3, 0): 2, (3, 1): 1, (3, 2): 0,
                (4, 0): 2, (4, 1): 1, (5, 0): 2}
    require(branch in ("", "cubic"), branch)
    samples = {1: [2, 1, 0, 0], 2: [2, 1, 0], 3: [2, 0, 0],
               4: [0, -1], 5: [-2]}
    return {(x, age): row[age] for x, row in samples.items()
            for age in range(len(row))}


def collision_rows(n: int, register: str, pairs: list[tuple[int, int]],
                   values: AgeTable, layer: int) -> list[dict]:
    rows = layer_rows(n, register, pairs, values)
    require([row["forced_layer"] for row in rows] == [layer] * len(pairs),
            (n, register, pairs, rows))
    return rows


def i_certificate(branch: str, residual: dict[int, Counter[int]]) -> dict:
    values = explicit_values("i", branch)
    assignments = {n: assignment_rows(n, "i", values) for n in (4, 5, 6)}
    for n, rows in assignments.items():
        require(layer_distribution(rows) == residual[n],
                ("i", branch, n, layer_distribution(rows), residual[n]))
    pairs = [(2, 5), (2, 6)] if branch == "A" else [(2, 6), (3, 6)]
    collision = collision_rows(7, "i", pairs, values, 6)
    require(residual[7][6] == 1, residual[7])
    forced = ({"H(2,0)": 2, "H(3,0)": 2, "H(2,1)": 1} if branch == "A"
              else {"H(2,0)": 2, "H(3,0)": 3, "H(2,1)": 0})
    return {
        "register": "i", "branch": branch,
        "rule_class": "k=i+j-H(i,a), H arbitrary",
        "order_4_and_5_forced_values": forced,
        "only_two_order_5_branches": True,
        "low_order_exact_matches": [4, 5, 6],
        "low_order_assignments": [row for n in (4, 5, 6) for row in assignments[n]],
        "collision_order": 7, "collision": collision,
        "forced_collision_layer": 6,
        "residual_capacity_at_collision_layer": residual[7][6],
        "uses_no_age_above_one_in_the_obstruction": True,
        "all_higher_age_values_and_all_polynomial_degrees_are_irrelevant": True,
        "class_falsified_by_this_finite_certificate": True,
        "solver_used": False, "general_multi_register_rules_excluded": False,
        "arbitrary_order_actual_target_theorem": False,
    }


def j_certificate(residual: dict[int, Counter[int]]) -> dict:
    values = explicit_values("j")
    assignments = {n: assignment_rows(n, "j", values) for n in (4, 5, 6)}
    for n, rows in assignments.items():
        require(layer_distribution(rows) == residual[n],
                ("j", n, layer_distribution(rows), residual[n]))
    extended = dict(values)
    extended[(6, 0)] = 2
    pairs = [(2, 6), (3, 6), (4, 6), (5, 6)]
    four_rows = layer_rows(7, "j", pairs, extended)
    require(layer_distribution(four_rows) == Counter({6: 1, 7: 1, 8: 1, 9: 1}),
            four_rows)
    remaining = residual[7] - layer_distribution(four_rows)
    require(remaining == Counter({7: 3, 8: 2}), remaining)
    return {
        "register": "j", "rule_class": "k=i+j-H(j,a), H arbitrary",
        "orders_4_through_6_unique_forced_values": {
            "H(3,0)": 2, "H(3,1)": 1, "H(3,2)": 0,
            "H(4,0)": 2, "H(4,1)": 1, "H(5,0)": 2,
        },
        "low_order_exact_matches": [4, 5, 6],
        "low_order_assignments": [row for n in (4, 5, 6) for row in assignments[n]],
        "order_7_forced_H6_0": 2,
        "order_7_age_zero_pairs_with_j6": [list(pair) for pair in pairs],
        "order_7_j6_assignment": four_rows,
        "remaining_residual_after_j6": integer_items(remaining),
        "order_7_age_one_pairs_with_j5": [[2, 5], [3, 5], [4, 5]],
        "layers_with_t_equal_H5_1": ["7-t", "8-t", "9-t"],
        "three_layers_are_distinct_consecutive_integers": True,
        "only_two_layer_values_remain": [7, 8],
        "no_choice_of_any_age_function_value_can_avoid_the_obstacle": True,
        "collision_order": 7, "forced_collision_layer": None,
        "residual_capacity_at_collision_layer": None,
        "class_falsified_by_this_finite_certificate": True,
        "solver_used": False, "general_multi_register_rules_excluded": False,
        "arbitrary_order_actual_target_theorem": False,
    }


def gap_certificate(residual: dict[int, Counter[int]]) -> dict:
    """Degree-independent two-layer-seven to two-layer-nine obstruction."""
    values = explicit_values("gap", "cubic")
    assignments = {n: assignment_rows(n, "gap", values) for n in range(4, 9)}
    for n, rows in assignments.items():
        require(layer_distribution(rows) == residual[n],
                ("gap", n, layer_distribution(rows), residual[n]))
    polynomial_rows = []
    for x in range(1, 6):
        samples = [values[(x, age)] for age in range(max(a for xx, a in values if xx == x) + 1)]
        coefficients = newton_coefficients(samples)
        require([integer_valued_polynomial_value(coefficients, age)
                 for age in range(len(samples))] == samples, (x, samples, coefficients))
        polynomial_rows.append({"gap_value": x, "samples": samples,
                                "newton_coefficients": coefficients,
                                "degree_at_most": len(coefficients) - 1})
    require(polynomial_rows[0]["newton_coefficients"] == [2, -1, 0, 1],
            polynomial_rows[0])

    # Only these six values are needed for the universal forcing argument.
    early = {(1, 0): 2, (1, 1): 1, (1, 2): 0,
             (2, 0): 2, (2, 1): 1, (3, 0): 2}
    p_pairs = [(2, 4), (2, 5), (2, 6)]
    fixed7_pairs = [(i, j) for i, j in
                    ((row["pair_i"], row["pair_j"]) for row in aors.overflow_records(7))
                    if (i, j) not in p_pairs]
    fixed7 = layer_rows(7, "gap", fixed7_pairs, early)
    fixed7_distribution = layer_distribution(fixed7)
    require(fixed7_distribution == Counter({7: 3, 8: 2, 9: 1}), fixed7_distribution)
    p_residual = residual[7] - fixed7_distribution
    require(p_residual == Counter({6: 1, 7: 1, 8: 1}), p_residual)

    # Their translates at order eight consequently occupy one each of 8,9,10.
    translated_p_pairs = [(3, 5), (3, 6), (3, 7)]
    translated_p_distribution = Counter({8: 1, 9: 1, 10: 1})
    old8_pairs = [(4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
    old8 = layer_rows(8, "gap", old8_pairs, early)
    old8_distribution = layer_distribution(old8)
    require(old8_distribution == Counter({9: 3, 10: 2, 11: 1}), old8_distribution)
    fixed8_distribution = old8_distribution + translated_p_distribution
    require(fixed8_distribution == Counter({8: 1, 9: 4, 10: 3, 11: 1}),
            fixed8_distribution)
    q_residual = residual[8] - fixed8_distribution
    require(q_residual == Counter({7: 2, 9: 1, 11: 1}), q_residual)
    q_pairs = [(2, 5), (2, 6), (2, 7), (3, 4)]
    all8_pairs = {(row["pair_i"], row["pair_j"]) for row in aors.overflow_records(8)}
    require(set(q_pairs) == all8_pairs - set(translated_p_pairs) - set(old8_pairs),
            q_pairs)

    direct_gap8 = translation_records(8, "gap", direct=True)
    by_start = {(row["start_i"], row["start_j"]): row for row in direct_gap8}
    translated_q = []
    for pair in q_pairs:
        row = by_start[pair]
        require((row["end_n"], row["end_i"], row["end_j"],
                 row["candidate_layer_shift"]) ==
                (9, pair[0] + 1, pair[1] + 1, 2), row)
        translated_q.append(row)
    require(residual[9][9] == 0 and residual[9][7] == 0, residual[9])
    return {
        "register": "gap", "rule_class": "k=i+j-H(j-i,a), H arbitrary",
        "early_unique_forced_values": {
            "H(1,0)": 2, "H(1,1)": 1, "H(1,2)": 0,
            "H(2,0)": 2, "H(2,1)": 1, "H(3,0)": 2,
        },
        "order_7_P_pairs": [list(pair) for pair in p_pairs],
        "order_7_fixed_distribution_without_P": integer_items(fixed7_distribution),
        "order_7_P_residual_layers": integer_items(p_residual),
        "order_7_P_layers_are_a_permutation_of_6_7_8": True,
        "order_8_translated_P_pairs": [list(pair) for pair in translated_p_pairs],
        "order_8_translated_P_distribution": integer_items(translated_p_distribution),
        "order_8_old_fixed_pairs": [list(pair) for pair in old8_pairs],
        "order_8_old_fixed_distribution": integer_items(old8_distribution),
        "order_8_Q_pairs": [list(pair) for pair in q_pairs],
        "order_8_Q_residual_layers": integer_items(q_residual),
        "order_8_exactly_two_Q_paths_at_layer_7": True,
        "order_8_Q_values_may_be_arbitrary_subject_only_to_this_capacity": True,
        "order_9_translated_Q_pairs": [[row["end_i"], row["end_j"]]
                                       for row in translated_q],
        "order_9_each_translated_Q_layer_is_its_order_8_layer_plus_2": True,
        "order_9_forced_layer_9_path_count_at_least": 2,
        "order_9_residual_capacity_at_layer_9": residual[9][9],
        "collision_order": 9, "forced_collision_layer": 9,
        "residual_capacity_at_collision_layer": 0,
        "no_choice_of_Q_or_any_higher_age_value_can_avoid_the_obstacle": True,
        "class_falsified_by_this_finite_certificate": True,
        "explicit_degree_3_completion_through_order_8": {
            "samples": polynomial_rows,
            "maximum_degree": 3,
            "H1_formula": "2-a+binomial(a,3)",
            "H2_formula": "2-a",
            "H3_formula": "2-2*a+2*binomial(a,2)",
            "H4_formula": "-a", "H5_formula": "-2",
            "low_order_exact_matches": [4, 5, 6, 7, 8],
            "low_order_assignments": [row for n in range(4, 9) for row in assignments[n]],
            "shows_that_the_quadratic_order_8_obstruction_is_not_universal": True,
        },
        "solver_used": False, "general_multi_register_rules_excluded": False,
        "arbitrary_order_actual_target_theorem": False,
    }


def saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit orders 4--9 finite audit; nothing enters build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = asow.saved_target_audit(path)
    residual = {
        row["n"]: Counter({key: value for key, value in row["residual_layers"]})
        for row in previous["orders"] if 4 <= row["n"] <= 9
    }
    require(set(residual) == set(range(4, 10)), residual.keys())
    require(residual[4] == Counter({3: 1}) and
            residual[5] == Counter({4: 2, 5: 1}) and
            residual[6] == Counter({5: 3, 6: 2, 7: 1}) and
            residual[7] == Counter({6: 1, 7: 4, 8: 3, 9: 1}) and
            residual[8] == Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}) and
            residual[9] == Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
            residual)
    certificates = [i_certificate("A", residual), i_certificate("B", residual),
                    j_certificate(residual), gap_certificate(residual)]
    return {
        "certificate_orders": [4, 9],
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "certificates": certificates,
        "minimum_failure_orders_in_this_saved_target": {"i": 7, "j": 7, "gap": 9},
        "all_three_arbitrary_register_age_function_classes_falsified": True,
        "all_finite_degree_polynomial_age_subclasses_falsified": True,
        "nonpolynomial_age_subclasses_also_falsified": True,
        "gap_has_explicit_degree_3_completion_through_order_8": True,
        "gap_order_9_obstruction_is_independent_of_all_polynomial_degrees": True,
        "target_file_read": True, "used_in_main_construction": False,
        "solver_used": False, "saved_target_provenance_independently_recomputed": False,
        "general_multi_register_rules_excluded": False,
        "general_shallow_only_repair_excluded": False,
        "actual_individual_target_exponents_identified": False,
        "oldest_first_deep_assignment_actual_status_identified": False,
        "arbitrary_order_actual_target_theorem": False,
        "natural_area_partner_constructed": False, "original_problem_solved": False,
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    parser.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    parser.add_argument("--target-audit", nargs="?", const=str(DEFAULT_TARGETS))
    args = parser.parse_args()
    if args.target_audit is not None:
        print(json.dumps(saved_target_audit(args.target_audit), ensure_ascii=False, indent=2))
        return
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else DEFAULT_WITNESS
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    result = build_analysis()
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
