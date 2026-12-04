#!/usr/bin/env python3
"""Round 126: jointly read but additively separable overflow registers.

For an overflow pair (i,j), write a=n-j-1 and consider the arbitrary integer
functions A(i,a), B(j,a).  The candidate layer is

    k=i+j-H(i,j,a),  H(i,j,a)=A(i,a)+B(j,a).

Jointly reading two registers does not make H nonseparable.  At fixed age every
mixed rectangle defect vanishes.  Conversely, on a Cartesian product domain,
zero mixed rectangle defects give an explicit A+B reconstruction; that converse
is not silently extended to the nonrectangular actual coordinate domain.

The main construction is target-free.  It replays actual paths, rectangles,
age-wise gauge transformations, and three coordinate translations.  A separate
saved-target audit directly evaluates one explicit finite A,B table at orders
4--9.  It uses no solver, no assignment variables, and no artificial coefficient
bound.  That finite completion is neither a natural statistic nor an
arbitrary-order construction, and it identifies no actual target assignment.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_overflow_arbitrary_age as aoaa
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合寄存器.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 100
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 9
MOTIONS = ("i", "j", "gap")
AgeTable = dict[tuple[int, int], int]


class VerificationError(ValueError):
    """A path, rectangle, translation, audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def validate_pair(i: int, j: int) -> None:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def validate_motion(motion: str) -> None:
    require(motion in MOTIONS, motion)


def validate_age_table(values: AgeTable) -> None:
    require(type(values) is dict, values)
    for key, value in values.items():
        require(type(key) is tuple and len(key) == 2 and
                all(type(item) is int for item in key) and key[1] >= 0 and
                type(value) is int, (key, value))


def joint_layer(n: int, i: int, j: int, A: AgeTable, B: AgeTable) -> int:
    """Evaluate k=i+j-A(i,a)-B(j,a) on one actual overflow path."""
    row = aors.overflow_coordinates(n, i, j)
    age = row["age"]
    validate_age_table(A)
    validate_age_table(B)
    require((i, age) in A and (j, age) in B, (n, i, j, age))
    return i + j - A[i, age] - B[j, age]


def mixed_rectangle_defect(i: int, j: int, other_i: int, other_j: int,
                           age: int, A: AgeTable, B: AgeTable) -> int:
    """Evaluate H(i,j)-H(i',j)-H(i,j')+H(i',j') at fixed age."""
    require(type(age) is int and age >= 0 and i < other_i and j < other_j,
            (i, j, other_i, other_j, age))
    for pair in ((i, j), (other_i, j), (i, other_j), (other_i, other_j)):
        validate_pair(*pair)
    validate_age_table(A)
    validate_age_table(B)
    keys = ((i, age), (other_i, age))
    other_keys = ((j, age), (other_j, age))
    require(all(key in A for key in keys) and
            all(key in B for key in other_keys), (keys, other_keys))

    def H(x: int, y: int) -> int:
        return A[x, age] + B[y, age]

    defect = H(i, j) - H(other_i, j) - H(i, other_j) + H(other_i, other_j)
    require(defect == 0, (i, j, other_i, other_j, age, defect))
    return defect


def translation_coordinates(motion: str, n: int, i: int, j: int) -> dict:
    """One age-preserving coordinate translation and its symbolic increments."""
    validate_motion(motion)
    start = aors.overflow_coordinates(n, i, j)
    if motion == "i":
        end_n, end_i, end_j, naive_shift = n + 1, i, j + 1, 1
        coordinate_motion = "(n,i,j)->(n+1,i,j+1)"
        a_increment = "0"
        b_increment = "B(j+1,a)-B(j,a)"
        layer_formula = "1-(B(j+1,a)-B(j,a))"
    elif motion == "j":
        require(i + 1 < j, (n, i, j, "no same-order j successor"))
        end_n, end_i, end_j, naive_shift = n, i + 1, j, 1
        coordinate_motion = "(n,i,j)->(n,i+1,j)"
        a_increment = "A(i+1,a)-A(i,a)"
        b_increment = "0"
        layer_formula = "1-(A(i+1,a)-A(i,a))"
    else:
        end_n, end_i, end_j, naive_shift = n + 1, i + 1, j + 1, 2
        coordinate_motion = "(n,i,j)->(n+1,i+1,j+1)"
        a_increment = "A(i+1,a)-A(i,a)"
        b_increment = "B(j+1,a)-B(j,a)"
        layer_formula = "2-(A(i+1,a)-A(i,a)+B(j+1,a)-B(j,a))"
    end = aors.overflow_coordinates(end_n, end_i, end_j)
    require(end["age"] == start["age"] and
            end["naive_layer"] == start["naive_layer"] + naive_shift,
            (motion, start, end))
    return {
        "motion": motion, "coordinate_motion": coordinate_motion,
        "start_n": n, "start_i": i, "start_j": j,
        "end_n": end_n, "end_i": end_i, "end_j": end_j,
        "age": start["age"], "age_preserved": True,
        "start_naive_layer": start["naive_layer"],
        "end_naive_layer": end["naive_layer"],
        "naive_layer_shift": naive_shift,
        "A_increment": a_increment, "B_increment": b_increment,
        "candidate_layer_shift_formula": layer_formula,
        "saved_target_read": False,
    }


def translation_records(n: int, motion: str, *, direct: bool = False) -> list[dict]:
    validate_order(n)
    validate_motion(motion)
    records = []
    for row in aors.overflow_records(n, direct=direct):
        i, j = row["pair_i"], row["pair_j"]
        if motion == "j" and i + 1 >= j:
            continue
        record = translation_coordinates(motion, n, i, j)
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
                    (motion, record, start_word, end_word))
            decoded = adrg.decode_word(end_word)
            require(decoded["kind"] == "shallow_pair" and
                    (decoded["pair_i"], decoded["pair_j"]) ==
                    (record["end_i"], record["end_j"]) and
                    not decoded["in_stable_range"], (record, decoded))
            record.update({"start_word": start_word, "end_word": end_word})
        records.append(record)
    return records


def translation_order_certificate(n: int, *, direct: bool = False) -> dict:
    rows = {motion: translation_records(n, motion, direct=direct)
            for motion in MOTIONS}
    counts = {motion: len(records) for motion, records in rows.items()}
    naive_shifts = {motion: sorted({row["naive_layer_shift"] for row in records})
                    for motion, records in rows.items()}
    formulas = {motion: sorted({row["candidate_layer_shift_formula"] for row in records})
                for motion, records in rows.items()}
    require(naive_shifts == {"i": [1], "j": [1] if rows["j"] else [], "gap": [2]},
            (n, naive_shifts))
    result = {
        "n": n, "translation_counts": counts,
        "naive_layer_shifts": naive_shifts,
        "candidate_layer_shift_formulas": formulas,
        "total_translations": sum(counts.values()),
        "direct_actual_paths_checked": direct,
        "candidate_layer_shifts_are_not_forced_to_be_constant": True,
        "saved_target_read": False,
    }
    if direct:
        result["records"] = [row for motion in MOTIONS for row in rows[motion]]
    return result


def translation_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "translation_counts", "naive_layer_shifts",
             "candidate_layer_shift_formulas", "total_translations")}


def demo_tables(direct_orders: list[dict]) -> tuple[AgeTable, AgeTable]:
    """Target-free integer functions used only to replay algebraic identities."""
    A = {}
    B = {}
    for order in direct_orders:
        for row in order["records"]:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            A[i, age] = i - 3 * age
            B[j, age] = 2 * j + age
    return A, B


def rectangle_certificate(direct_orders: list[dict]) -> dict:
    """Enumerate actual fixed-age rectangles; each defect is exactly zero."""
    points: dict[int, dict[tuple[int, int], dict]] = defaultdict(dict)
    for order in direct_orders:
        for row in order["records"]:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            require((i, j) not in points[age], (i, j, age, "duplicate coordinate"))
            points[age][i, j] = row
    A, B = demo_tables(direct_orders)
    rectangle_count = 0
    examples = []
    for age in sorted(points):
        points_at_age = points[age]
        xs = sorted({i for i, _ in points_at_age})
        ys = sorted({j for _, j in points_at_age})
        for i, other_i in itertools.combinations(xs, 2):
            for j, other_j in itertools.combinations(ys, 2):
                corners = ((i, j), (other_i, j), (i, other_j), (other_i, other_j))
                if not all(corner in points_at_age for corner in corners):
                    continue
                defect = mixed_rectangle_defect(i, j, other_i, other_j, age, A, B)
                require(defect == 0, (age, corners))
                rectangle_count += 1
                if len(examples) < 3:
                    examples.append({
                        "age": age,
                        "corners_n_i_j": [[points_at_age[corner]["n"], *corner]
                                          for corner in corners],
                        "mixed_rectangle_defect": defect,
                    })
    require(rectangle_count > 0, "no actual fixed-age rectangle representative")
    return {
        "correction_form": "H(i,j,a)=A(i,a)+B(j,a)",
        "defect": "H(i,j,a)-H(i',j,a)-H(i,j',a)+H(i',j',a)=0",
        "identity_proved_by_cancellation": True,
        "actual_coordinate_rectangles_checked": rectangle_count,
        "examples": examples,
        "cartesian_product_converse": (
            "on I(a)xJ(a), choose i0,j0 and set "
            "A(i,a)=H(i,j0,a)-H(i0,j0,a), B(j,a)=H(i0,j,a)"
        ),
        "converse_limited_to_cartesian_product_domain": True,
        "converse_asserted_on_actual_nonrectangular_domain": False,
        "identity_assigns_no_target_layer": True,
        "saved_target_read": False,
    }


def gauge_certificate(direct_orders: list[dict]) -> dict:
    """Replay A->A+c(a), B->B-c(a) on every direct actual path."""
    A, B = demo_tables(direct_orders)
    ages = {age for _, age in A}
    shifts = {age: 2 * age - 1 for age in ages}
    shifted_A = {key: value + shifts[key[1]] for key, value in A.items()}
    shifted_B = {key: value - shifts[key[1]] for key, value in B.items()}
    checked = 0
    examples = []
    for order in direct_orders:
        n = order["n"]
        for row in order["records"]:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            before = joint_layer(n, i, j, A, B)
            after = joint_layer(n, i, j, shifted_A, shifted_B)
            correction_before = A[i, age] + B[j, age]
            correction_after = shifted_A[i, age] + shifted_B[j, age]
            require(before == after and correction_before == correction_after,
                    (n, i, j, age, before, after))
            if len(examples) < 3:
                examples.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                                 "c_age": shifts[age], "H_before": correction_before,
                                 "H_after": correction_after, "layer": before})
            checked += 1
    require(checked == 131, checked)
    return {
        "gauge": "(A(i,a),B(j,a))->(A(i,a)+c(a),B(j,a)-c(a))",
        "one_independent_gauge_function_for_each_age": True,
        "H_and_candidate_layer_are_invariant": True,
        "actual_paths_checked": checked, "examples": examples,
        "saved_target_read": False,
    }


def translation_numeric_certificate() -> dict:
    """Numerically instantiate the three symbolic formulas on one actual triple."""
    n, i, j = 7, 2, 5
    age = n - j - 1
    A = {(x, age): x - 3 * age for x in (i, i + 1)}
    B = {(y, age): 2 * y + age for y in (j, j + 1)}
    rows = []
    for motion in MOTIONS:
        record = translation_coordinates(motion, n, i, j)
        start_layer = joint_layer(n, i, j, A, B)
        end_layer = joint_layer(record["end_n"], record["end_i"], record["end_j"], A, B)
        delta_A = (A[i + 1, age] - A[i, age]) if motion in ("j", "gap") else 0
        delta_B = (B[j + 1, age] - B[j, age]) if motion in ("i", "gap") else 0
        expected = record["naive_layer_shift"] - delta_A - delta_B
        require(end_layer - start_layer == expected,
                (motion, start_layer, end_layer, delta_A, delta_B, expected))
        rows.append({**record, "start_layer": start_layer, "end_layer": end_layer,
                     "numeric_A_increment": delta_A, "numeric_B_increment": delta_B,
                     "numeric_candidate_layer_shift": end_layer - start_layer})
    require([row["numeric_candidate_layer_shift"] for row in rows] == [-1, 0, -1], rows)
    return {
        "start_n_i_j": [n, i, j], "age": age,
        "demo_A": "A(i,a)=i-3a", "demo_B": "B(j,a)=2j+a",
        "records": rows,
        "shows_old_constant_single_register_shifts_need_not_hold": True,
        "demo_is_not_a_natural_area_partner": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only target-free algebra and actual-coordinate replay data."""
    formula = [aors.formula_order_certificate(n)
               for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [aors.direct_order_certificate(n)
              for n in range(4, DIRECT_MAX_ORDER + 1)]
    formula_translations = [translation_order_certificate(n)
                            for n in range(4, FORMULA_MAX_ORDER)]
    direct_translations = [translation_order_certificate(n, direct=True)
                           for n in range(4, DIRECT_MAX_ORDER)]
    for formula_row, direct_row in zip(formula, direct):
        require({key: formula_row[key] for key in
                 ("n", "overflow_pair_count", "ages", "register_values")} ==
                {key: direct_row[key] for key in
                 ("n", "overflow_pair_count", "ages", "register_values")},
                (direct_row["n"], "formula/direct coordinate census"))
    for formula_row, direct_row in zip(formula_translations, direct_translations):
        require(translation_signature(formula_row) == translation_signature(direct_row),
                (direct_row["n"], "formula/direct joint translation census"))
    formula_positions = sum(row["overflow_pair_count"] for row in formula)
    direct_positions = sum(row["overflow_pair_count"] for row in direct)
    require((formula_positions, direct_positions) == (84281, 131),
            (formula_positions, direct_positions))
    translation_totals = {
        motion: sum(row["translation_counts"][motion] for row in formula_translations)
        for motion in MOTIONS
    }
    direct_translation_totals = {
        motion: sum(row["translation_counts"][motion] for row in direct_translations)
        for motion in MOTIONS
    }
    require(translation_totals == {"i": 81784, "j": 79337, "gap": 81784},
            translation_totals)
    require(direct_translation_totals == {"i": 98, "j": 71, "gap": 98},
            direct_translation_totals)
    rectangles = rectangle_certificate(direct)
    gauge = gauge_certificate(direct)
    numeric = translation_numeric_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-joint-registers-round126-v1",
            "round": 126, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "two_register_additive_rule_class_defined": True,
            "zero_mixed_rectangle_identity_proved": True,
            "cartesian_product_converse_proved": True,
            "actual_nonrectangular_domain_converse_claimed": False,
            "age_wise_gauge_freedom_proved": True,
            "joint_translation_increment_formulas_proved": True,
            "finite_saved_target_completion_in_main_witness": False,
            "arbitrary_order_joint_rule_constructed": False,
            "nonzero_mixed_rectangle_rule_constructed": False,
            "general_nonseparable_rules_excluded": False,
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
            "finite_replay_is_not_the_arbitrary_order_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1",
            "joint_rule": "k=i+j-H(i,j,a), H(i,j,a)=A(i,a)+B(j,a)",
            "A_and_B_are_arbitrary_integer_valued_functions": True,
            "mixed_rectangle_defect": (
                "H(i,j,a)-H(i',j,a)-H(i,j',a)+H(i',j',a)"
            ),
            "gauge": "A(i,a)->A(i,a)+c(a), B(j,a)->B(j,a)-c(a)",
            "i_translation": (
                "(n,i,j)->(n+1,i,j+1); "
                "k shifts by 1-(B(j+1,a)-B(j,a))"
            ),
            "j_translation": (
                "(n,i,j)->(n,i+1,j), i+1<j; "
                "k shifts by 1-(A(i+1,a)-A(i,a))"
            ),
            "gap_translation": (
                "(n,i,j)->(n+1,i+1,j+1); "
                "k shifts by 2-(A(i+1,a)-A(i,a)+B(j+1,a)-B(j,a))"
            ),
            "cartesian_converse_reconstruction": (
                "A(i,a)=H(i,j0,a)-H(i0,j0,a), B(j,a)=H(i0,j,a)"
            ),
        },
        "arbitrary_order_theorems": {
            "joint_reading_does_not_imply_nonseparability": True,
            "every_two_register_additive_rule_has_zero_mixed_rectangle_defect": True,
            "zero_defect_implies_additive_separation_on_a_cartesian_product": True,
            "zero_defect_converse_on_the_actual_nonrectangular_domain_is_not_claimed": True,
            "gauge_freedom_is_independent_at_each_age": True,
            "three_translations_preserve_age_and_have_explicit_nonconstant_layer_formulas": True,
            "old_constant_layer_shifts_1_1_2_do_not_extend_to_the_joint_class": True,
            "actual_target_assignment_follows": False,
        },
        "formula_orders": formula,
        "direct_orders": direct,
        "formula_translation_orders": formula_translations,
        "direct_translation_orders": direct_translations,
        "rectangle_certificate": rectangles,
        "gauge_certificate": gauge,
        "translation_numeric_certificate": numeric,
        "summary": {
            "formula_orders": len(formula),
            "formula_overflow_positions": formula_positions,
            "direct_orders": len(direct),
            "direct_overflow_paths": direct_positions,
            "formula_translation_orders": len(formula_translations),
            "formula_joint_coordinate_translations": translation_totals,
            "formula_total_translations": sum(translation_totals.values()),
            "direct_translation_orders": len(direct_translations),
            "direct_joint_coordinate_translations": direct_translation_totals,
            "direct_total_translations": sum(direct_translation_totals.values()),
            "actual_fixed_age_rectangles": rectangles[
                "actual_coordinate_rectangles_checked"],
            "gauge_paths_checked": gauge["actual_paths_checked"],
            "numeric_candidate_layer_shifts": [
                row["numeric_candidate_layer_shift"] for row in numeric["records"]],
            "saved_target_completion_in_main_witness": False,
            "arbitrary_order_joint_rule_constructed": False,
            "nonzero_mixed_rectangle_rule_constructed": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def explicit_joint_values() -> tuple[AgeTable, AgeTable]:
    """The finite table used only by the isolated orders 4--9 target audit."""
    A = {
        (2, 0): 0, (3, 0): 0, (4, 0): 1, (5, 0): 1, (6, 0): 2, (7, 0): 2,
        (2, 1): 0, (3, 1): 1, (4, 1): 0, (5, 1): 0, (6, 1): 0,
        (2, 2): -2, (3, 2): -1, (4, 2): 0, (5, 2): 0,
        (3, 3): 0, (4, 3): -2,
    }
    B = {
        (3, 0): 2, (4, 0): 2, (5, 0): 2, (6, 0): 2, (7, 0): 0, (8, 0): -1,
        (3, 1): 1, (4, 1): 1, (5, 1): 0, (6, 1): 1, (7, 1): 1,
        (3, 2): 0, (4, 2): 0, (5, 2): 0, (6, 2): -1,
        (4, 3): -1, (5, 3): 0,
    }
    validate_age_table(A)
    validate_age_table(B)
    require(len(A) == len(B) == 17, (len(A), len(B)))
    return A, B


def assignment_rows(n: int, A: AgeTable, B: AgeTable) -> list[dict]:
    """Directly evaluate every actual path; there are no assignment variables."""
    rows = []
    for row in aors.overflow_records(n, direct=True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        layer = joint_layer(n, i, j, A, B)
        rows.append({
            "n": n, "pair_i": i, "pair_j": j, "age": age,
            "A_i_age": A[i, age], "B_j_age": B[j, age],
            "H_value": A[i, age] + B[j, age], "forced_layer": layer,
            "path_word": row["path_word"],
        })
    return rows


def layer_distribution(rows: list[dict]) -> Counter[int]:
    return Counter(row["forced_layer"] for row in rows)


def joint_completion_certificate(residual: dict[int, Counter[int]],
                                 previous: dict) -> dict:
    """A solver-free finite certificate for H=A+B at orders 4--9."""
    A, B = explicit_joint_values()
    assignments = {n: assignment_rows(n, A, B)
                   for n in range(4, AUDIT_MAX_ORDER + 1)}
    for n, rows in assignments.items():
        require(layer_distribution(rows) == residual[n],
                (n, layer_distribution(rows), residual[n]))
    used_A = {(row["pair_i"], row["age"])
              for rows in assignments.values() for row in rows}
    used_B = {(row["pair_j"], row["age"])
              for rows in assignments.values() for row in rows}
    require(used_A == set(A) and used_B == set(B), (used_A, used_B))
    total = sum(len(rows) for rows in assignments.values())
    require(total == 49 and len({row["path_word"] for rows in assignments.values()
                                for row in rows}) == 49, total)
    old_failures = previous["minimum_failure_orders_in_this_saved_target"]
    require(old_failures == {"i": 7, "j": 7, "gap": 9}, old_failures)
    return {
        "rule_class": "k=i+j-A(i,a)-B(j,a), A and B arbitrary integers",
        "explicit_A": [[i, age, A[i, age]] for i, age in sorted(A)],
        "explicit_B": [[j, age, B[j, age]] for j, age in sorted(B)],
        "A_value_count": len(A), "B_value_count": len(B),
        "every_listed_value_is_used": True,
        "orders_with_exact_residual_match": list(range(4, AUDIT_MAX_ORDER + 1)),
        "path_counts_by_order": {str(n): len(assignments[n]) for n in assignments},
        "total_actual_paths": total,
        "all_49_actual_path_words_are_distinct": True,
        "low_order_assignments": [row for n in assignments for row in assignments[n]],
        "layer_distributions": {str(n): integer_items(layer_distribution(assignments[n]))
                                for n in assignments},
        "mixed_rectangle_defect_for_this_entire_rule_class": 0,
        "completion_is_additively_separable_not_a_mixed_coupling": True,
        "nontrivial_A_and_B_values_are_used": True,
        "degenerate_i_only_or_j_only_completion_through_order_9_is_excluded_by_round125": True,
        "round125_minimum_failure_orders": old_failures,
        "solver_used": False, "binary_assignment_variables_used": False,
        "artificial_coefficient_bound_used": False,
        "arbitrary_order_completion_constructed": False,
        "natural_area_partner_constructed": False,
        "actual_individual_target_exponents_identified": False,
    }


def saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit orders 4--9 finite audit; nothing enters build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = aoaa.saved_target_audit(path)
    residual = {
        int(n): Counter({layer: multiplicity for layer, multiplicity in rows})
        for n, rows in previous["residual_layers"].items()
        if 4 <= int(n) <= AUDIT_MAX_ORDER
    }
    require(set(residual) == set(range(4, AUDIT_MAX_ORDER + 1)), residual.keys())
    require(residual[4] == Counter({3: 1}) and
            residual[5] == Counter({4: 2, 5: 1}) and
            residual[6] == Counter({5: 3, 6: 2, 7: 1}) and
            residual[7] == Counter({6: 1, 7: 4, 8: 3, 9: 1}) and
            residual[8] == Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}) and
            residual[9] == Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
            residual)
    completion = joint_completion_certificate(residual, previous)
    return {
        "certificate_orders": [4, AUDIT_MAX_ORDER],
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "explicit_joint_completion": completion,
        "two_register_additive_class_has_explicit_completion_through_order_9": True,
        "old_single_register_obstructions_extend_to_this_joint_class": False,
        "saved_target_requires_nonzero_mixed_rectangle_defect_through_order_9": False,
        "joint_reading_is_equated_with_nonseparability": False,
        "target_file_read": True, "used_in_main_construction": False,
        "solver_used": False, "saved_target_provenance_independently_recomputed": False,
        "arbitrary_order_joint_completion_constructed": False,
        "general_nonseparable_pair_age_rule_excluded": False,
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
