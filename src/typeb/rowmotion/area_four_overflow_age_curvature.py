#!/usr/bin/env python3
"""Round 124: register-controlled constant age curvature on overflow paths.

For an overflow pair (i,j), write a=n-j-1 and choose x=i, x=j, or x=j-i.
The rule class studied here is

    k=i+j-f(x)-a*g(x)-binomial(a,2)*h(x),
    H(x,a)=f(x)+a*g(x)+binomial(a,2)*h(x).

Thus k has age increment -g(x)-a*h(x), second age difference -h(x), and
vanishing third age difference.  The rectangle defect has both slope and
curvature factors.  The main construction reads no saved target.  A separate
finite audit covers every low-order branch and falsifies all three register
choices by explicit residual-capacity obstacles, without a solver.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from math import comb
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_age_slope as aofs
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区年龄曲率.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 100
DIRECT_MAX_ORDER = 12
REGISTERS = ("i", "j", "gap")
GAP_PERMUTATIONS = tuple(itertools.permutations((6, 7, 8)))
GAP_SECOND_EIGHT_PAIRS = ((3, 5), (3, 5), (3, 6), (3, 7), (3, 6), (3, 7))


class VerificationError(ValueError):
    """A path, age window, finite-audit, or witness check failed."""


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


def age_curvature_layer(n: int, i: int, j: int, register: str,
                        f: dict[int, int], g: dict[int, int],
                        h: dict[int, int]) -> int:
    """Evaluate the rule; parameters below the current age are not required."""
    row = aors.overflow_coordinates(n, i, j)
    x = register_value(register, i, j)
    age = row["age"]
    require(x in f and (age < 1 or x in g) and (age < 2 or x in h),
            (n, i, j, register, x, age))
    require(all(type(value) is int for values in (f, g, h) for value in values.values()),
            (f, g, h))
    slope = g[x] if age >= 1 else 0
    curvature = h[x] if age >= 2 else 0
    return i + j - f[x] - age * slope - comb(age, 2) * curvature


def transition_coordinates(n: int, i: int, j: int) -> dict:
    return aofs.transition_coordinates(n, i, j)


def transition_records(n: int, *, direct: bool = False) -> list[dict]:
    return aofs.transition_records(n, direct=direct)


def transition_order_certificate(n: int, *, direct: bool = False) -> dict:
    return aofs.transition_order_certificate(n, direct=direct)


def transition_signature(row: dict) -> dict:
    return aofs.transition_signature(row)


def triple_coordinates(n: int, i: int, j: int) -> dict:
    """Two adjacent age transitions n->n+1->n+2 in one overflow window."""
    validate_order(n)
    validate_pair(i, j)
    row = aors.overflow_coordinates(n, i, j)
    age = row["age"]
    require(age + 1 < i, (n, i, j, "third age leaves overflow window"))
    middle = aors.overflow_coordinates(n + 1, i, j)
    end = aors.overflow_coordinates(n + 2, i, j)
    require((middle["age"], end["age"]) == (age + 1, age + 2),
            (n, i, j, middle, end))
    return {
        "n": n, "middle_n": n + 1, "end_n": n + 2,
        "pair_i": i, "pair_j": j,
        "age": age, "middle_age": age + 1, "end_age": age + 2,
        "register_i": i, "register_j": j, "register_gap": j - i,
        "naive_layer": i + j,
        "suffix": "EENE" if age == 0 else "NENE",
    }


def triple_records(n: int, *, direct: bool = False) -> list[dict]:
    validate_order(n)
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            coordinates = asow.pair_coordinates(n, i, j)
            if not coordinates["overflow"] or coordinates["age"] + 1 >= i:
                continue
            record = triple_coordinates(n, i, j)
            if direct:
                age = record["age"]
                start = asow.shallow_pair_word(i, j, age)
                middle = asow.shallow_pair_word(i, j, age + 1)
                end = asow.shallow_pair_word(i, j, age + 2)
                suffix = record["suffix"]
                for order, word in ((n, start), (n + 1, middle), (n + 2, end)):
                    gsp.validate_word(order, word)
                cells = asow.pair_cells(i, j)
                require(end == start + suffix and
                        research.area(start) == research.area(middle) ==
                        research.area(end) == 4 and
                        research.path_cells(start) == research.path_cells(middle) ==
                        research.path_cells(end) == cells,
                        (n, i, j, age, start, middle, end))
                record.update({"start_word": start, "middle_word": middle,
                               "end_word": end})
            records.append(record)
    return records


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values)]


def triple_order_certificate(n: int, *, direct: bool = False) -> dict:
    records = triple_records(n, direct=direct)
    by_register = {}
    for register in REGISTERS:
        values = Counter(register_value(register, row["pair_i"], row["pair_j"])
                         for row in records)
        by_register[register] = integer_items(values)
    suffixes = Counter(row["suffix"] for row in records)
    result = {
        "n": n, "middle_n": n + 1, "end_n": n + 2,
        "triple_count": len(records), "by_register": by_register,
        "by_suffix": [[key, suffixes[key]] for key in ("EENE", "NENE")],
        "direct_actual_suffix_and_area_cells_checked": direct,
        "saved_target_read": False,
    }
    if direct:
        result["records"] = records
    return result


def triple_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "middle_n", "end_n", "triple_count", "by_register", "by_suffix")}


def build_analysis() -> dict:
    """Build the target-free path/age-window witness; never enter target audit."""
    formula = [aors.formula_order_certificate(n)
               for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [aors.direct_order_certificate(n)
              for n in range(4, DIRECT_MAX_ORDER + 1)]
    formula_transitions = [transition_order_certificate(n)
                           for n in range(4, FORMULA_MAX_ORDER)]
    direct_transitions = [transition_order_certificate(n, direct=True)
                          for n in range(4, DIRECT_MAX_ORDER)]
    formula_triples = [triple_order_certificate(n)
                       for n in range(4, FORMULA_MAX_ORDER - 1)]
    direct_triples = [triple_order_certificate(n, direct=True)
                      for n in range(4, DIRECT_MAX_ORDER - 1)]
    for formula_row, direct_row in zip(formula_transitions, direct_transitions):
        require(transition_signature(formula_row) == transition_signature(direct_row),
                (direct_row["n"], "formula/direct transition census"))
    for formula_row, direct_row in zip(formula_triples, direct_triples):
        require(triple_signature(formula_row) == triple_signature(direct_row),
                (direct_row["n"], "formula/direct triple census"))
    formula_positions = sum(row["overflow_pair_count"] for row in formula)
    direct_positions = sum(row["overflow_pair_count"] for row in direct)
    formula_transition_count = sum(row["transition_count"] for row in formula_transitions)
    direct_transition_count = sum(row["transition_count"] for row in direct_transitions)
    formula_triple_count = sum(row["triple_count"] for row in formula_triples)
    direct_triple_count = sum(row["triple_count"] for row in direct_triples)
    require((formula_positions, direct_positions) == (84281, 131),
            (formula_positions, direct_positions))
    require((formula_transition_count, direct_transition_count) == (79528, 86),
            (formula_transition_count, direct_transition_count))
    require((formula_triple_count, direct_triple_count) == (74872, 50),
            (formula_triple_count, direct_triple_count))
    direct_suffixes = Counter()
    direct_triple_suffixes = Counter()
    for row in direct_transitions:
        direct_suffixes.update(dict(row["by_suffix"]))
    for row in direct_triples:
        direct_triple_suffixes.update(dict(row["by_suffix"]))
    require(direct_suffixes == Counter({"EE": 36, "NE": 50}), direct_suffixes)
    require(direct_triple_suffixes == Counter({"EENE": 28, "NENE": 22}),
            direct_triple_suffixes)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-age-curvature-round124-v1",
            "round": 124, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "closed_overflow_paths_age_transitions_and_triples_replayed": True,
            "constant_register_controlled_age_curvature_proved": True,
            "rectangle_defect_slope_curvature_factorization_proved": True,
            "finite_saved_target_falsifications_in_main_witness": False,
            "age_curvature_rule_constructed": False,
            "general_nonlinear_or_nonseparable_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_position_orders": [4, FORMULA_MAX_ORDER],
            "formula_transition_orders": [4, FORMULA_MAX_ORDER - 1],
            "formula_triple_orders": [4, FORMULA_MAX_ORDER - 2],
            "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
            "direct_actual_transition_orders": [4, DIRECT_MAX_ORDER - 1],
            "direct_actual_triple_orders": [4, DIRECT_MAX_ORDER - 2],
            "main_build_has_no_saved_target_audit": True,
            "finite_path_replay_is_not_the_algebraic_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1",
            "internal_registers": {"i": "i", "j": "j", "gap": "j-i"},
            "age_curvature_rule": "k=i+j-f(x)-a*g(x)-binomial(a,2)*h(x), x in {i,j,j-i}",
            "correction": "H(x,a)=f(x)+a*g(x)+binomial(a,2)*h(x)",
            "fixed_pair_transition": "age a->a+1 with 0<=a<i; exactly i transitions per pair",
            "candidate_layer_increment": "k(a+1)-k(a)=-g(x)-a*h(x)",
            "second_age_difference": "k(a+2)-2*k(a+1)+k(a)=-h(x)",
            "third_age_difference": "k(a+3)-3*k(a+2)+3*k(a+1)-k(a)=0",
            "rectangle_defect": "H(x,a)+H(y,b)-H(x,b)-H(y,a)=(a-b)(g(x)-g(y))+(binomial(a,2)-binomial(b,2))(h(x)-h(y))",
            "actual_suffix": "EE for age 0->1; NE for every later age transition",
            "actual_two_step_suffix": "EENE from age 0; NENE from every positive age",
        },
        "arbitrary_order_theorems": {
            "each_fixed_pair_has_exactly_i_adjacent_overflow_age_transitions": True,
            "every_transition_preserves_the_four_area_cells": True,
            "register_controlled_age_curvature_has_increment_minus_g_minus_a_h": True,
            "register_controlled_age_curvature_has_second_difference_minus_h": True,
            "register_controlled_age_curvature_has_zero_third_difference": True,
            "rectangle_defect_factors_into_slope_and_curvature_differences": True,
            "zero_curvature_is_exactly_the_round123_subclass": True,
            "equal_register_slopes_and_curvatures_give_zero_defect_and_round122_quadratic_additive_subclass": True,
            "actual_target_assignment_follows": False,
        },
        "formula_orders": formula,
        "direct_orders": direct,
        "formula_transition_orders": formula_transitions,
        "direct_transition_orders": direct_transitions,
        "formula_triple_orders": formula_triples,
        "direct_triple_orders": direct_triples,
        "summary": {
            "formula_orders": len(formula),
            "formula_overflow_positions": formula_positions,
            "formula_transition_orders": len(formula_transitions),
            "formula_adjacent_age_transitions": formula_transition_count,
            "formula_triple_orders": len(formula_triples),
            "formula_two_step_age_windows": formula_triple_count,
            "direct_orders": len(direct),
            "direct_overflow_paths": direct_positions,
            "direct_transition_orders": len(direct_transitions),
            "direct_adjacent_age_transitions": direct_transition_count,
            "direct_triple_orders": len(direct_triples),
            "direct_two_step_age_windows": direct_triple_count,
            "direct_EE_transitions": direct_suffixes["EE"],
            "direct_NE_transitions": direct_suffixes["NE"],
            "direct_EENE_windows": direct_triple_suffixes["EENE"],
            "direct_NENE_windows": direct_triple_suffixes["NENE"],
            "constant_second_age_difference_proved": True,
            "rectangle_defect_factorization_proved": True,
            "saved_target_falsifications_in_main_witness": False,
            "general_nonlinear_or_nonseparable_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def gap_branch_name(permutation: tuple[int, int, int]) -> str:
    require(permutation in GAP_PERMUTATIONS, permutation)
    return "layers_" + "_".join(str(value) for value in permutation)


def normalized_values(register: str, branch: str = "") -> tuple[
        dict[int, int], dict[int, int], dict[int, int]]:
    """Explicit low-order parameters; absent values have not entered the rule."""
    validate_register(register)
    if register == "i":
        require(branch in ("g2_minus_one", "g2_minus_two", "g2_minus_one_curved"), branch)
        if branch == "g2_minus_one":
            return {2: 2, 3: 2, 4: 3}, {2: -1, 3: -2}, {2: 0}
        if branch == "g2_minus_two":
            return {2: 2, 3: 3, 4: 4}, {2: -2, 3: -2}, {2: 0}
        return {2: 2, 3: 2, 4: 4}, {2: -1, 3: -2}, {2: -1}
    if register == "j":
        require(not branch, branch)
        return {3: 2, 4: 2, 5: 2}, {3: -1, 4: -1}, {3: 0}
    branches = tuple(gap_branch_name(permutation) for permutation in GAP_PERMUTATIONS)
    require(branch in branches, branch)
    index = branches.index(branch)
    first, second, third = GAP_PERMUTATIONS[index]
    return ({1: 2, 2: 2, 3: 2, 4: 8 - third},
            {1: -1, 2: -1, 3: 5 - second},
            {1: 0, 2: 6 - first})


def assignment_rows(n: int, register: str, f: dict[int, int],
                    g: dict[int, int], h: dict[int, int]) -> list[dict]:
    rows = []
    for row in aors.overflow_records(n, direct=True):
        i, j = row["pair_i"], row["pair_j"]
        layer = age_curvature_layer(n, i, j, register, f, g, h)
        rows.append({
            "n": n, "pair_i": i, "pair_j": j, "age": row["age"],
            "register": register, "register_value": register_value(register, i, j),
            "forced_layer": layer, "path_word": row["path_word"],
        })
    return rows


def layer_distribution(rows: list[dict]) -> Counter[int]:
    return Counter(row["forced_layer"] for row in rows)


def layer_rows(n: int, register: str, pairs: list[tuple[int, int]],
               f: dict[int, int], g: dict[int, int], h: dict[int, int]) -> list[dict]:
    rows = []
    for i, j in pairs:
        forced = age_curvature_layer(n, i, j, register, f, g, h)
        row = aors.overflow_coordinates(n, i, j)
        rows.append({
            **row, "register": register,
            "register_value": register_value(register, i, j),
            "forced_layer": forced,
            "path_word": asow.shallow_pair_word(i, j, row["age"]),
        })
    return rows


def collision_rows(n: int, register: str, pairs: list[tuple[int, int]],
                   f: dict[int, int], g: dict[int, int], h: dict[int, int],
                   layer: int) -> list[dict]:
    rows = layer_rows(n, register, pairs, f, g, h)
    require([row["forced_layer"] for row in rows] == [layer] * len(rows),
            (n, register, pairs, rows))
    return rows


def parameter_items(values: dict[int, int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values)]


def j_order_seven_obstacle(f: dict[int, int], g: dict[int, int],
                           h: dict[int, int], residual: dict[int, Counter[int]]) -> dict:
    """After the four j=6 paths, three consecutive j=5 layers cannot fit."""
    extended_f = dict(f)
    extended_f[6] = 2
    pairs = [(2, 6), (3, 6), (4, 6), (5, 6)]
    rows = layer_rows(7, "j", pairs, extended_f, g, h)
    distribution = layer_distribution(rows)
    require(distribution == Counter({6: 1, 7: 1, 8: 1, 9: 1}), distribution)
    remaining = residual[7] - distribution
    require(remaining == Counter({7: 3, 8: 2}), remaining)
    require(set(remaining) == {7, 8}, remaining)
    return {
        "obstacle_kind": "three_consecutive_layers_in_two_layer_residual",
        "order_7_age_zero_pairs_with_j6": [[i, 6] for i in (2, 3, 4, 5)],
        "order_7_four_consecutive_layers_forced_to_6_7_8_9": True,
        "order_7_forced_f6": 2,
        "order_7_j6_assignment": rows,
        "remaining_residual_after_j6": integer_items(remaining),
        "order_7_age_one_pairs_with_j5": [[2, 5], [3, 5], [4, 5]],
        "order_7_j5_layers_before_choosing_g5": ["5-g(5)", "6-g(5)", "7-g(5)"],
        "three_j5_layers_are_pairwise_distinct_consecutive_integers": True,
        "only_two_layer_values_remain": [7, 8],
        "no_choice_of_g5_or_any_curvature_parameter_can_avoid_the_obstacle": True,
    }


def class_certificate(register: str, branch: str,
                      residual: dict[int, Counter[int]]) -> dict:
    """Explicit finite proof; called only by the isolated target audit."""
    f, g, h = normalized_values(register, branch)
    low_orders = (4, 5, 6, 7) if register == "gap" else (4, 5, 6)
    assignments = {n: assignment_rows(n, register, f, g, h) for n in low_orders}
    for n, rows in assignments.items():
        require(layer_distribution(rows) == residual[n],
                (register, branch, n, layer_distribution(rows), residual[n]))
    extra = {}
    if register == "i":
        collision_order = 7
        pairs = ([(2, 5), (2, 6)] if branch != "g2_minus_two"
                 else [(2, 6), (3, 6)])
        collision = collision_rows(7, register, pairs, f, g, h, 6)
        collision_layer = 6
        obstacle_kind = "layer_collision"
    elif register == "j":
        collision_order = 7
        collision_layer = None
        collision = []
        obstacle_kind = "three_consecutive_layers_in_two_layer_residual"
        extra = j_order_seven_obstacle(f, g, h, residual)
    else:
        collision_order = 8
        index = tuple(gap_branch_name(permutation)
                      for permutation in GAP_PERMUTATIONS).index(branch)
        pairs = [(3, 4), GAP_SECOND_EIGHT_PAIRS[index]]
        collision = collision_rows(8, register, pairs, f, g, h, 8)
        collision_layer = 8
        obstacle_kind = "layer_collision"
        extra = {
            "order_7_first_three_forced_layers": list(GAP_PERMUTATIONS[index]),
            "order_7_remaining_layer_permutation_is_one_of_exactly_six": True,
            "order_8_common_forced_eight_pair": [3, 4],
            "order_8_second_forced_eight_pair": list(GAP_SECOND_EIGHT_PAIRS[index]),
        }
    if collision_layer is not None:
        require(residual[collision_order][collision_layer] == 1,
                residual[collision_order])
    return {
        "register": register,
        "rule_class": "k=i+j-f(x)-a*g(x)-binomial(a,2)*h(x)",
        "branch": branch or "unique_low_order_branch",
        "normalized_f": parameter_items(f),
        "normalized_g": parameter_items(g),
        "normalized_h": parameter_items(h),
        "unlisted_parameters_are_not_fixed_by_these_low_orders": True,
        "low_order_exact_matches": list(low_orders),
        "low_order_assignments": [row for n in low_orders for row in assignments[n]],
        "collision_order": collision_order,
        "obstacle_kind": obstacle_kind,
        "collision": collision,
        "forced_collision_layer": collision_layer,
        "residual_capacity_at_collision_layer": (
            residual[collision_order][collision_layer] if collision_layer is not None else None),
        "class_falsified_by_this_finite_certificate": True,
        "solver_used": False,
        "general_nonlinear_or_nonseparable_rules_excluded": False,
        "arbitrary_order_actual_target_theorem": False,
        **extra,
    }


def saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit orders 4--8 finite audit; no result enters build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = asow.saved_target_audit(path)
    residual = {
        row["n"]: Counter({key: value for key, value in row["residual_layers"]})
        for row in previous["orders"] if 4 <= row["n"] <= 8
    }
    require(set(residual) == {4, 5, 6, 7, 8}, residual.keys())
    require(residual[4] == Counter({3: 1}) and
            residual[5] == Counter({4: 2, 5: 1}) and
            residual[6] == Counter({5: 3, 6: 2, 7: 1}) and
            residual[7] == Counter({6: 1, 7: 4, 8: 3, 9: 1}) and
            residual[8] == Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}), residual)
    certificates = [
        class_certificate("i", "g2_minus_one", residual),
        class_certificate("i", "g2_minus_two", residual),
        class_certificate("j", "", residual),
    ] + [class_certificate("gap", gap_branch_name(permutation), residual)
         for permutation in GAP_PERMUTATIONS]
    curved_f, curved_g, curved_h = normalized_values("i", "g2_minus_one_curved")
    curved_assignments = {n: assignment_rows(n, "i", curved_f, curved_g, curved_h)
                          for n in (4, 5, 6)}
    for n, rows in curved_assignments.items():
        require(layer_distribution(rows) == residual[n],
                ("curved", n, layer_distribution(rows), residual[n]))
    require(curved_h[2] == -1, curved_h)
    return {
        "certificate_orders": [4, 8],
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "i_two_order_5_branches_have_explicit_order_6_completions": True,
        "i_nonzero_curvature_order_6_completion": {
            "branch": "g2_minus_one_curved", "normalized_f": parameter_items(curved_f),
            "normalized_g": parameter_items(curved_g), "normalized_h": parameter_items(curved_h),
            "h2": curved_h[2], "exact_orders": [4, 5, 6],
            "assignments": [row for n in (4, 5, 6) for row in curved_assignments[n]],
            "shows_that_low_orders_do_not_force_all_curvatures_to_zero": True,
        },
        "j_has_unique_low_order_certificate_through_order_6": True,
        "j_order_6_forced_h3": 0,
        "gap_six_order_7_branches_have_exact_assignments": True,
        "gap_order_7_layer_permutations": [list(permutation) for permutation in GAP_PERMUTATIONS],
        "gap_nonzero_h2_branch_count": 4,
        "minimum_failure_orders_in_this_saved_target": {"i": 7, "j": 7, "gap": 8},
        "certificates": certificates,
        "all_three_register_controlled_age_curvature_classes_falsified": True,
        "target_file_read": True,
        "used_in_main_construction": False,
        "solver_used": False,
        "saved_target_provenance_independently_recomputed": False,
        "general_nonlinear_or_nonseparable_rules_excluded": False,
        "general_shallow_only_repair_excluded": False,
        "actual_individual_target_exponents_identified": False,
        "oldest_first_deep_assignment_actual_status_identified": False,
        "arbitrary_order_actual_target_theorem": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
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
