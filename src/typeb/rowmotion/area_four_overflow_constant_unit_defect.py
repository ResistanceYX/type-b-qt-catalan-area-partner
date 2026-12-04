#!/usr/bin/env python3
"""Round 128: the complete class with constant unit defect at each age.

On the actual triangular domain D_a, constant unit defects c(a) are exactly
H=A_H+B_H+c(a)M_0, where M_0=(i-r)(j-i-1).  Every rectangle defect is
c(a)(i'-i)(j'-j), and all three age-preserving layer increments have explicit
formulas.  These are arbitrary-order algebraic theorems, not a natural
statistic or an arbitrary-order saved-target completion.

A strictly separated saved-target audit evaluates one explicit integer table
at orders 4--9.  It completes the same residuals as round 126 while choosing
c(0)=1 and c(a)=0 for a!=0.  Thus a nonseparable finite completion exists, but
is not forced and does not identify the actual individual target exponents.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from collections.abc import Callable
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区常单位缺陷.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区常单位缺陷有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 9
MOTIONS = ("i", "j", "gap")
AgeTable = dict[tuple[int, int], int]
IntFunction = Callable[[int, int], int]
CurveFunction = Callable[[int], int]


class VerificationError(ValueError):
    """A classification, orbit, finite audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def anchor(age: int) -> int:
    return aoti.anchor(age)


def interaction(i: int, j: int, age: int) -> int:
    return aoti.demo_interaction(i, j, age)


def demo_A(i: int, age: int) -> int:
    require(type(i) is int and type(age) is int and age >= 0, (i, age))
    return i * i - 5 * i - 3 * age * i


def demo_B(j: int, age: int) -> int:
    require(type(j) is int and type(age) is int and age >= 0, (j, age))
    return (age + 1) * j


def demo_c(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return age % 3 - 1


def demo_rule(i: int, j: int, age: int) -> int:
    aoti.validate_domain(i, j, age)
    return demo_A(i, age) + demo_B(j, age) + demo_c(age) * interaction(i, j, age)


def candidate_layer(n: int, i: int, j: int, A: IntFunction,
                    B: IntFunction, c: CurveFunction) -> int:
    row = aors.overflow_coordinates(n, i, j)
    age = row["age"]
    H = A(i, age) + B(j, age) + c(age) * interaction(i, j, age)
    require(type(H) is int, (n, i, j, age, H))
    return i + j - H


def validate_age_table(values: AgeTable) -> None:
    require(type(values) is dict, values)
    for key, value in values.items():
        require(type(key) is tuple and len(key) == 2 and
                all(type(item) is int for item in key) and key[1] >= 0 and
                type(value) is int, (key, value))


def table_layer(n: int, i: int, j: int, A: AgeTable, B: AgeTable,
                c: CurveFunction) -> int:
    validate_age_table(A)
    validate_age_table(B)
    row = aors.overflow_coordinates(n, i, j)
    age = row["age"]
    require((i, age) in A and (j, age) in B, (n, i, j, age))
    return i + j - A[i, age] - B[j, age] - c(age) * interaction(i, j, age)


def domain_certificate() -> dict:
    """Finite replay of the already-proved shifted-triangle coordinate domain."""
    formula_counts = []
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = aors.overflow_records(n)
        for row in rows:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            aoti.validate_domain(i, j, age)
            require(n == j + age + 1, (n, i, j, age))
        formula_counts.append(len(rows))
    direct_counts = []
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct = aors.overflow_records(n, direct=True)
        formula = aors.overflow_records(n)
        require([(r["pair_i"], r["pair_j"], r["age"]) for r in direct] ==
                [(r["pair_i"], r["pair_j"], r["age"]) for r in formula],
                (n, "formula/direct actual coordinates"))
        require(all(type(row["path_word"]) is str and
                    research.area(row["path_word"]) == 4 for row in direct),
                (n, "direct actual path words"))
        direct_counts.append(len(direct))
    require(sum(formula_counts) == 18271 and sum(direct_counts) == 131,
            (sum(formula_counts), sum(direct_counts)))
    return {
        "formula_orders": [4, FORMULA_MAX_ORDER],
        "formula_overflow_positions": sum(formula_counts),
        "formula_path_counts_by_order": formula_counts,
        "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
        "direct_overflow_paths": sum(direct_counts),
        "direct_path_counts_by_order": direct_counts,
        "domain": "D(a)={(i,j):i>=max(2,a),j>i}; n=j+a+1",
        "formula_and_direct_path_records_agree_through_order_12": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def classification_certificate() -> dict:
    """Replay necessity, sufficiency, normalization, gauge, and rectangles."""
    points: dict[int, dict[tuple[int, int], int]] = defaultdict(dict)
    for age in range(8):
        r = anchor(age)
        for i in range(r, r + 5):
            for j in range(i + 1, r + 9):
                n = j + age + 1
                points[age][i, j] = n

    position_count = gauge_count = 0
    examples = []
    wanted = {(0, 3, 5), (1, 3, 5), (2, 4, 6), (7, 8, 10)}
    for age, pts in points.items():
        r = anchor(age)
        for (i, j), n in pts.items():
            value = demo_rule(i, j, age)
            normal = aoti.canonical_decomposition(demo_rule, i, j, age)
            expected_A = demo_A(i, age) - demo_A(r, age)
            expected_B = demo_B(j, age) + demo_A(r, age)
            expected_M = demo_c(age) * interaction(i, j, age)
            require((normal["A"], normal["B"], normal["M"], normal["H"]) ==
                    (expected_A, expected_B, expected_M, value),
                    (age, i, j, normal))
            shift = 2 * age - 1
            gauged = ((demo_A(i, age) + shift) + (demo_B(j, age) - shift) +
                      demo_c(age) * interaction(i, j, age))
            require(gauged == value, (age, i, j, gauged, value))
            require(candidate_layer(n, i, j, demo_A, demo_B, demo_c) ==
                    i + j - value, (n, i, j))
            gauge_count += 1
            position_count += 1
            if (age, i, j) in wanted:
                examples.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                                 "c_age": demo_c(age), "H_value": value,
                                 "candidate_layer": i + j - value,
                                 "normal_form": normal})

    unit_squares = 0
    nonzero_unit_squares = 0
    for age, pts in points.items():
        for i, j in pts:
            corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
            if not all(corner in pts for corner in corners):
                continue
            defect = aoti.unit_defect(demo_rule, i, j, age)
            require(defect == demo_c(age), (age, i, j, defect))
            unit_squares += 1
            nonzero_unit_squares += defect != 0

    rectangles = 0
    nonzero_rectangles = 0
    for age, pts in points.items():
        xs = sorted({i for i, _ in pts})
        ys = sorted({j for _, j in pts})
        for i, other_i in itertools.combinations(xs, 2):
            for j, other_j in itertools.combinations(ys, 2):
                corners = ((i, j), (other_i, j), (i, other_j), (other_i, other_j))
                if not all(corner in pts for corner in corners):
                    continue
                defect = aoti.rectangle_defect(demo_rule, i, j,
                                               other_i, other_j, age)
                expected = demo_c(age) * (other_i - i) * (other_j - j)
                require(defect == expected, (age, corners, defect, expected))
                rectangles += 1
                nonzero_rectangles += defect != 0

    require((position_count, gauge_count, unit_squares, rectangles) ==
            (240, 240, 144, 840),
            (position_count, gauge_count, unit_squares, rectangles))
    require(nonzero_unit_squares == 90 and nonzero_rectangles == 525,
            (nonzero_unit_squares, nonzero_rectangles))
    require(len(examples) == len(wanted), examples)
    return {
        "class": "H(i,j,a)=A_H(i,a)+B_H(j,a)+c(a)M_0(i,j,a)",
        "M_0": "M_0(i,j,a)=(i-max(2,a))*(j-i-1)",
        "necessity": (
            "if every legal unit defect at age a is c(a), then unit-square "
            "telescoping gives M_H=c(a)M_0"
        ),
        "sufficiency": "every A+B+c(a)M_0 has constant unit defect c(a)",
        "canonical_A": "A_H(i,a)=A(i,a)-A(r,a)",
        "canonical_B": "B_H(j,a)=B(j,a)+A(r,a)",
        "canonical_M": "M_H(i,j,a)=c(a)M_0(i,j,a)",
        "unnormalized_gauge": "A->A+g(a), B->B-g(a) leaves H and k unchanged",
        "c_is_read_from_any_legal_unit_square": True,
        "rectangle_defect": "R_{i,i';j,j'}H(a)=c(a)(i'-i)(j'-j)",
        "age_rule_is_separable_exactly_when_c_age_is_zero": True,
        "positions_checked": position_count,
        "gauge_invariances_checked": gauge_count,
        "unit_squares_checked": unit_squares,
        "nonzero_unit_squares_in_demo": nonzero_unit_squares,
        "rectangles_checked": rectangles,
        "nonzero_rectangles_in_demo": nonzero_rectangles,
        "demo_zero_defect_ages": [1, 4, 7],
        "demo_nonzero_defect_ages": [0, 2, 3, 5, 6],
        "examples": examples,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def translation_coordinates(motion: str, n: int, i: int, j: int) -> dict:
    require(motion in MOTIONS, motion)
    start = aors.overflow_coordinates(n, i, j)
    if motion == "i":
        end_n, end_i, end_j = n + 1, i, j + 1
        naive_shift = 1
        interaction_formula = "i-r"
        layer_formula = "1-Delta_jB-c(a)(i-r)"
    elif motion == "j":
        require(i + 1 < j, (n, i, j))
        end_n, end_i, end_j = n, i + 1, j
        naive_shift = 1
        interaction_formula = "j-2i+r-2"
        layer_formula = "1-Delta_iA-c(a)(j-2i+r-2)"
    else:
        end_n, end_i, end_j = n + 1, i + 1, j + 1
        naive_shift = 2
        interaction_formula = "j-i-1"
        layer_formula = "2-Delta_iA-Delta_jB-c(a)(j-i-1)"
    end = aors.overflow_coordinates(end_n, end_i, end_j)
    require(end["age"] == start["age"] and
            end["naive_layer"] == start["naive_layer"] + naive_shift,
            (motion, start, end))
    return {"motion": motion, "start_n_i_j": [n, i, j],
            "end_n_i_j": [end_n, end_i, end_j], "age": start["age"],
            "naive_layer_shift": naive_shift,
            "M_0_difference_formula": interaction_formula,
            "candidate_layer_shift_formula": layer_formula}


def translation_evaluation(motion: str, n: int, i: int, j: int,
                           A: IntFunction = demo_A, B: IntFunction = demo_B,
                           c: CurveFunction = demo_c) -> dict:
    record = translation_coordinates(motion, n, i, j)
    age = record["age"]
    r = anchor(age)
    start_H = A(i, age) + B(j, age) + c(age) * interaction(i, j, age)
    start_layer = candidate_layer(n, i, j, A, B, c)
    _, end_i, end_j = record["end_n_i_j"]
    end_n = record["end_n_i_j"][0]
    end_layer = candidate_layer(end_n, end_i, end_j, A, B, c)
    delta_A = A(i + 1, age) - A(i, age) if motion in ("j", "gap") else 0
    delta_B = B(j + 1, age) - B(j, age) if motion in ("i", "gap") else 0
    if motion == "i":
        delta_M = i - r
        naive_shift = 1
    elif motion == "j":
        delta_M = j - 2 * i + r - 2
        naive_shift = 1
    else:
        delta_M = j - i - 1
        naive_shift = 2
    end_H = A(end_i, age) + B(end_j, age) + c(age) * interaction(end_i, end_j, age)
    require(end_H - start_H == delta_A + delta_B + c(age) * delta_M,
            (record, start_H, end_H, delta_A, delta_B, delta_M))
    expected = naive_shift - delta_A - delta_B - c(age) * delta_M
    shift = end_layer - start_layer
    require(shift == expected, (record, start_layer, end_layer, expected))
    record.update({"start_H": start_H, "end_H": end_H,
                   "start_layer": start_layer, "end_layer": end_layer,
                   "numeric_A_increment": delta_A, "numeric_B_increment": delta_B,
                   "numeric_c_age": c(age), "numeric_M_0_difference": delta_M,
                   "numeric_candidate_layer_shift": shift})
    return record


def translation_certificate() -> dict:
    formula_counts = {motion: 0 for motion in MOTIONS}
    direct_counts = {motion: 0 for motion in MOTIONS}
    for n in range(4, FORMULA_MAX_ORDER):
        for row in aors.overflow_records(n):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                translation_evaluation(motion, n, i, j)
                formula_counts[motion] += 1
    for n in range(4, DIRECT_MAX_ORDER):
        for row in aors.overflow_records(n, direct=True):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                record = translation_evaluation(motion, n, i, j)
                end_n, end_i, end_j = record["end_n_i_j"]
                end = aoti.actual_record(end_n, end_i, end_j)
                require(end["age"] == record["age"] and
                        research.area(end["path_word"]) == 4,
                        (motion, row, end))
                direct_counts[motion] += 1
    require(formula_counts == {"i": 17374, "j": 16507, "gap": 17374},
            formula_counts)
    require(direct_counts == {"i": 98, "j": 71, "gap": 98}, direct_counts)
    numeric = [translation_evaluation(motion, 7, 3, 6) for motion in MOTIONS]
    return {
        "T_i": "(n,i,j)->(n+1,i,j+1)",
        "T_j": "(n,i,j)->(n,i+1,j), i+1<j",
        "T_g": "(n,i,j)->(n+1,i+1,j+1)",
        "i_increment": "Delta k=1-Delta_jB-c(a)(i-r)",
        "j_increment": "Delta k=1-Delta_iA-c(a)(j-2i+r-2)",
        "gap_increment": "Delta k=2-Delta_iA-Delta_jB-c(a)(j-i-1)",
        "formula_translation_start_orders": [4, FORMULA_MAX_ORDER - 1],
        "formula_translations_checked": formula_counts,
        "formula_total_translations": sum(formula_counts.values()),
        "direct_translation_start_orders": [4, DIRECT_MAX_ORDER - 1],
        "direct_actual_translations_checked": direct_counts,
        "direct_total_actual_translations": sum(direct_counts.values()),
        "numeric_start_n_i_j": [7, 3, 6],
        "numeric_records": numeric,
        "numeric_candidate_layer_shifts": [r["numeric_candidate_layer_shift"]
                                            for r in numeric],
        "no_target_support_or_nonnegative_layer_bound_is_assumed": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build the target-free arbitrary-order classification witness only."""
    domain = domain_certificate()
    classification = classification_certificate()
    translations = translation_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-constant-unit-defect-round128-v1",
            "round": 128, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "constant_unit_defect_class_completely_parametrized": True,
            "canonical_normal_form_and_gauge_described": True,
            "general_rectangle_defect_formula_proved": True,
            "age_wise_nonseparability_criterion_proved": True,
            "three_general_orbit_increment_formulas_proved": True,
            "finite_saved_target_completion_in_main_witness": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_the_arbitrary_order_proof": True,
            "isolated_audit_witness": "见证/行运动/面积四越区常单位缺陷有限审计.json",
        },
        "definitions": {
            "age": "a=n-j-1", "anchor": "r(a)=max(2,a)",
            "rule": "k=i+j-H, H=A+B+c(a)M_0",
            "constant_unit_defect": "delta_H(u,v,a)=c(a) at every legal unit square",
            "canonical_form": "H=A_H+B_H+c(a)M_0 with A_H(r)=0",
            "M_0": "(i-r)(j-i-1)",
            "rectangle_defect": "c(a)(i'-i)(j'-j)",
            "nonseparability_criterion": "nonseparable on D_a exactly when c(a)!=0",
        },
        "arbitrary_order_theorems": {
            "constant_unit_defects_integrate_to_c_times_M_0": True,
            "every_stated_A_B_c_rule_has_the_stated_constant_unit_defect": True,
            "normalized_representation_is_unique": True,
            "unnormalized_representation_has_one_age_wise_gauge": True,
            "all_mixed_rectangle_defects_follow_the_product_formula": True,
            "three_age_preserving_orbit_formulas_hold": True,
            "finite_saved_target_completion_is_not_an_arbitrary_order_theorem": True,
            "actual_target_assignment_follows": False,
        },
        "domain_certificate": domain,
        "classification_certificate": classification,
        "translation_certificate": translations,
        "summary": {
            "formula_orders": FORMULA_MAX_ORDER - 3,
            "formula_overflow_positions": domain["formula_overflow_positions"],
            "direct_overflow_paths": domain["direct_overflow_paths"],
            "classification_positions_checked": classification["positions_checked"],
            "classification_unit_squares_checked": classification["unit_squares_checked"],
            "classification_rectangles_checked": classification["rectangles_checked"],
            "nonzero_classification_rectangles": classification[
                "nonzero_rectangles_in_demo"],
            "formula_total_translations": translations["formula_total_translations"],
            "direct_total_actual_translations": translations[
                "direct_total_actual_translations"],
            "numeric_candidate_layer_shifts": translations[
                "numeric_candidate_layer_shifts"],
            "finite_nonseparable_saved_target_completion_in_main_witness": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def audit_c(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return int(age == 0)


def explicit_constant_defect_values() -> tuple[AgeTable, AgeTable]:
    """The explicit finite table; it is used only by the isolated target audit."""
    A = {
        (2, 0): -2, (3, 0): -2, (4, 0): 0, (5, 0): 1, (6, 0): 4, (7, 0): 4,
        (2, 1): 0, (3, 1): 0, (4, 1): 0, (5, 1): 2, (6, 1): 1,
        (2, 2): -1, (3, 2): 0, (4, 2): 0, (5, 2): 1,
        (3, 3): 0, (4, 3): 0,
    }
    B = {
        (3, 0): 4, (4, 0): 4, (5, 0): 4, (6, 0): 2, (7, 0): 0, (8, 0): -2,
        (3, 1): 1, (4, 1): 0, (5, 1): 0, (6, 1): -1, (7, 1): -1,
        (3, 2): 0, (4, 2): 0, (5, 2): -1, (6, 2): -2,
        (4, 3): 0, (5, 3): -3,
    }
    validate_age_table(A)
    validate_age_table(B)
    require(len(A) == len(B) == 17, (len(A), len(B)))
    require(max(map(abs, [*A.values(), *B.values()])) == 4, (A, B))
    return A, B


def audit_rule(i: int, j: int, age: int, A: AgeTable, B: AgeTable) -> int:
    aoti.validate_domain(i, j, age)
    require((i, age) in A and (j, age) in B, (i, j, age))
    return A[i, age] + B[j, age] + audit_c(age) * interaction(i, j, age)


def audit_assignment_rows(n: int, A: AgeTable, B: AgeTable) -> list[dict]:
    rows = []
    for row in aors.overflow_records(n, direct=True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        m = interaction(i, j, age)
        H = audit_rule(i, j, age, A, B)
        layer = table_layer(n, i, j, A, B, audit_c)
        require(layer == i + j - H, (n, i, j, age, layer, H))
        rows.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                     "A_i_age": A[i, age], "B_j_age": B[j, age],
                     "c_age": audit_c(age), "M_0_value": m,
                     "H_value": H, "forced_layer": layer,
                     "path_word": row["path_word"]})
    return rows


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit finite saved-target audit; never called by build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = aojr.saved_target_audit(path)
    residual = {int(n): Counter({layer: multiplicity
                                 for layer, multiplicity in rows})
                for n, rows in previous["residual_layers"].items()
                if 4 <= int(n) <= AUDIT_MAX_ORDER}
    require(set(residual) == set(range(4, AUDIT_MAX_ORDER + 1)), residual.keys())
    expected = {
        4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
        8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
        9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
    }
    require(residual == expected, residual)
    A, B = explicit_constant_defect_values()
    assignments = {n: audit_assignment_rows(n, A, B)
                   for n in range(4, AUDIT_MAX_ORDER + 1)}
    for n, rows in assignments.items():
        require(Counter(row["forced_layer"] for row in rows) == residual[n],
                (n, rows, residual[n]))
    used_A = {(row["pair_i"], row["age"]) for rows in assignments.values() for row in rows}
    used_B = {(row["pair_j"], row["age"]) for rows in assignments.values() for row in rows}
    require(used_A == set(A) and used_B == set(B), (used_A, used_B))
    all_rows = [row for n in assignments for row in assignments[n]]
    require(len(all_rows) == 49 and len({row["path_word"] for row in all_rows}) == 49,
            len(all_rows))
    require(sum(row["M_0_value"] for row in all_rows) == 55 and
            sum(row["M_0_value"] != 0 for row in all_rows) == 19, all_rows)

    old_rows = previous["explicit_joint_completion"]["low_order_assignments"]
    old = {(row["n"], row["pair_i"], row["pair_j"], row["age"], row["path_word"]):
           row["forced_layer"] for row in old_rows}
    require(len(old) == 49, len(old))
    differences = {str(n): 0 for n in assignments}
    for row in all_rows:
        key = (row["n"], row["pair_i"], row["pair_j"], row["age"], row["path_word"])
        require(key in old, key)
        differences[str(row["n"])] += row["forced_layer"] != old[key]
    require(differences == {"4": 0, "5": 0, "6": 5, "7": 5, "8": 10, "9": 13},
            differences)

    corners = ((2, 4), (3, 4), (2, 5), (3, 5))
    corner_values = [{"n": j + 1, "pair_i": i, "pair_j": j, "age": 0,
                      "H_value": audit_rule(i, j, 0, A, B),
                      "forced_layer": table_layer(j + 1, i, j, A, B, audit_c)}
                     for i, j in corners]
    defect = aoti.rectangle_defect(lambda i, j, age: audit_rule(i, j, age, A, B),
                                   2, 4, 3, 5, 0)
    require(defect == 1 and [row["H_value"] for row in corner_values] == [2, 2, 2, 3],
            (defect, corner_values))
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-constant-unit-defect-finite-audit-round128-v1",
            "round": 128, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "finite_nonseparable_completion_constructed_through_order_9": True,
            "finite_nonseparable_completion_already_visible_through_order_6": True,
            "round126_separable_completion_also_exists": True,
            "saved_target_requires_nonzero_unit_defect": False,
            "c_zero_is_forced_by_the_saved_target": False,
            "individual_layer_assignment_is_unique": False,
            "arbitrary_order_completion_constructed": False,
            "saved_target_provenance_independently_recomputed": False,
            "actual_individual_target_exponents_identified": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "rule": "k=i+j-A(i,a)-B(j,a)-c(a)M_0; c(a)=1 if a=0, otherwise 0",
        "explicit_A": [[i, age, A[i, age]] for i, age in sorted(A)],
        "explicit_B": [[j, age, B[j, age]] for j, age in sorted(B)],
        "A_value_count": len(A), "B_value_count": len(B),
        "maximum_absolute_A_or_B_value": 4,
        "every_listed_A_and_B_value_is_used": True,
        "orders_with_exact_residual_match": list(range(4, AUDIT_MAX_ORDER + 1)),
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "path_counts_by_order": {str(n): len(assignments[n]) for n in assignments},
        "total_actual_paths": len(all_rows),
        "all_49_actual_path_words_are_distinct": True,
        "low_order_assignments": all_rows,
        "layer_distributions": {str(n): integer_items(Counter(
            row["forced_layer"] for row in assignments[n])) for n in assignments},
        "nonzero_M_0_positions": 19, "sum_of_M_0_values": 55,
        "first_actual_nonzero_rectangle": {
            "age": 0, "corners_n_i_j": [[row["n"], row["pair_i"], row["pair_j"]]
                                         for row in corner_values],
            "corner_records": corner_values, "rectangle_defect": defect,
            "all_four_corners_have_orders_at_most_6": True,
            "a_separable_rule_would_have_defect_zero": True,
        },
        "comparison_with_round126_separable_completion": {
            "same_residual_distributions_through_order_9": True,
            "different_individual_layers_by_order": differences,
            "different_individual_layers_total": sum(differences.values()),
            "first_divergent_order": 6,
            "aggregate_residual_does_not_identify_individual_assignment": True,
            "existence_of_this_completion_does_not_exclude_the_separable_one": True,
        },
        "finite_completion_is_not_a_natural_statistic": True,
        "arbitrary_order_extension_is_not_constructed": True,
        "actual_target_assignment_follows": False,
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def verify_audit_witness(path: str | Path = DEFAULT_AUDIT_WITNESS,
                         target_path: str | Path = DEFAULT_TARGETS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_saved_target_audit(target_path)
    require(raw == rebuilt, "saved audit witness differs from deterministic reconstruction")
    return {"total_actual_paths": rebuilt["total_actual_paths"],
            "rectangle_defect": rebuilt["first_actual_nonzero_rectangle"]["rectangle_defect"],
            "different_individual_layers_total": rebuilt[
                "comparison_with_round126_separable_completion"][
                    "different_individual_layers_total"],
            "original_problem_solved": rebuilt["metadata"]["original_problem_solved"]}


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
    action.add_argument("--audit-output")
    action.add_argument("--verify-audit", nargs="?", const=str(DEFAULT_AUDIT_WITNESS))
    action.add_argument("--target-audit", nargs="?", const=str(DEFAULT_TARGETS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    elif args.verify_audit is not None:
        print(json.dumps(verify_audit_witness(args.verify_audit), ensure_ascii=False, indent=2))
    elif args.target_audit is not None:
        print(json.dumps(build_saved_target_audit(args.target_audit),
                         ensure_ascii=False, indent=2))
    elif args.audit_output:
        write_new(build_saved_target_audit(), Path(args.audit_output))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
