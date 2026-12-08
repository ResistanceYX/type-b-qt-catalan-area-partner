#!/usr/bin/env python3
"""Round 131: vertical unit curvature and non-arithmetic overflow cohorts.

Write x=i-r and z=j-r-1.  Require every legal unit-square defect of H to be
independent of x, hence equal to delta(z,a).  On the full shifted triangle this
is equivalent to H=A(x,a)+B(z,a)+xD(z,a), where delta=D(z+1)-D(z).  The main
construction is target-free.  It also proves the cohort transition rule: the
old prefix receives a constant plus a linear term in x, all old second
 differences are preserved, and only one new tail second difference appears.

A strictly isolated saved-target audit gives an explicit non-arithmetic,
nonseparable completion through order seven.  In particular age one has cohort
[8,7,7], whereas round 130 forced an arithmetic triple.  No completion beyond
order seven, arbitrary-order target theorem, natural statistic or actual target
assignment is claimed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from collections.abc import Callable
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区纵向曲率输运.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区纵向曲率输运有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 7
MOTIONS = ("i", "j", "gap")
IntFunction = Callable[[int, int], int]
HFunction = Callable[[int, int, int], int]
Tables = dict[str, dict[int, int]]
Completion = dict[int, dict[str, tuple[int, ...]]]


class VerificationError(ValueError):
    """A vertical-curvature, cohort, finite audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def anchor(age: int) -> int:
    return aoti.anchor(age)


def validate_age(age: int) -> None:
    require(type(age) is int and age >= 0, age)


def validate_xz(x: int, z: int) -> None:
    require(type(x) is int and type(z) is int and x >= 0 and z >= x, (x, z))


def demo_A(x: int, age: int) -> int:
    require(type(x) is int and x >= 0, x)
    validate_age(age)
    return x * x - (age + 1) * x


def demo_B(z: int, age: int) -> int:
    require(type(z) is int and z >= 0, z)
    validate_age(age)
    return (age + 2) * z - z * z


def demo_D(z: int, age: int) -> int:
    """Normalized D: D(0)=D(1)=0 and nonconstant vertical differences."""
    require(type(z) is int and z >= 0, z)
    validate_age(age)
    if z == 0:
        return 0
    c, e = age % 3 - 1, (age + 1) % 3 - 1
    return c * (z - 1) * (z - 2) // 2 + e * (z - 1)


def vertical_H(i: int, j: int, age: int, A: IntFunction = demo_A,
               B: IntFunction = demo_B, D: IntFunction = demo_D) -> int:
    aoti.validate_domain(i, j, age)
    r = anchor(age)
    x, z = i - r, j - r - 1
    values = (A(x, age), B(z, age), D(z, age))
    require(all(type(value) is int for value in values), (i, j, age, values))
    return values[0] + values[1] + x * values[2]


def vertical_layer(n: int, i: int, j: int, A: IntFunction = demo_A,
                   B: IntFunction = demo_B, D: IntFunction = demo_D) -> int:
    row = aors.overflow_coordinates(n, i, j)
    return i + j - vertical_H(i, j, row["age"], A, B, D)


def recover_vertical_tables(age: int, H: HFunction, max_x: int,
                            max_z: int) -> Tables:
    """Canonical recovery with A(0)=0 and D(0)=D(1)=0."""
    validate_age(age)
    require(type(max_x) is int and type(max_z) is int and
            0 <= max_x <= max_z and max_z >= 1, (max_x, max_z))
    r = anchor(age)
    D: dict[int, int] = {0: 0, 1: 0}
    for z in range(1, max_z):
        delta = aoti.unit_defect(H, r, r + 1 + z, age)
        D[z + 1] = D[z] + delta

    def S(x: int, z: int) -> int:
        return H(r + x, r + 1 + z, age) - x * D[z]

    B = {z: S(0, z) for z in range(max_z + 1)}
    A = {x: S(x, x) - S(0, x) for x in range(max_x + 1)}
    require(A[0] == 0 and D[0] == D[1] == 0, (A, D))
    for x in range(max_x + 1):
        for z in range(x, max_z + 1):
            require(H(r + x, r + 1 + z, age) == A[x] + B[z] + x * D[z],
                    (age, x, z))
    return {"A": A, "B": B, "D": D}


def birth_order(age: int) -> int:
    validate_age(age)
    return age + anchor(age) + 2


def cohort_length(n: int, age: int) -> int:
    require(type(n) is int and n >= 4, n)
    validate_age(age)
    return max(0, n - age - anchor(age) - 1)


def cohort_coordinates(n: int, age: int) -> list[tuple[int, int]]:
    length = cohort_length(n, age)
    r, j = anchor(age), n - age - 1
    return [(r + x, j) for x in range(length)]


def cohort_layers_z(age: int, z: int, A: IntFunction = demo_A,
                    B: IntFunction = demo_B, D: IntFunction = demo_D) -> list[int]:
    validate_age(age)
    require(type(z) is int and z >= 0, z)
    r = anchor(age)
    return [2 * r + 1 + x + z - A(x, age) - B(z, age) - x * D(z, age)
            for x in range(z + 1)]


def cohort_layers(n: int, age: int, A: IntFunction = demo_A,
                  B: IntFunction = demo_B, D: IntFunction = demo_D) -> list[int]:
    length = cohort_length(n, age)
    return cohort_layers_z(age, length - 1, A, B, D) if length else []


def second_differences(values: list[int]) -> list[int]:
    return [values[x + 1] - 2 * values[x] + values[x - 1]
            for x in range(1, len(values) - 1)]


def translation_coordinates(motion: str, n: int, i: int, j: int) -> dict:
    require(motion in MOTIONS, motion)
    start = aors.overflow_coordinates(n, i, j)
    if motion == "i":
        end_n, end_i, end_j, shift = n + 1, i, j + 1, 1
    elif motion == "j":
        require(i + 1 < j, (n, i, j))
        end_n, end_i, end_j, shift = n, i + 1, j, 1
    else:
        end_n, end_i, end_j, shift = n + 1, i + 1, j + 1, 2
    end = aors.overflow_coordinates(end_n, end_i, end_j)
    require(end["age"] == start["age"] and
            end["naive_layer"] == start["naive_layer"] + shift,
            (motion, start, end))
    return {"motion": motion, "start_n_i_j": [n, i, j],
            "end_n_i_j": [end_n, end_i, end_j], "age": start["age"],
            "naive_layer_shift": shift}


def translation_evaluation(motion: str, n: int, i: int, j: int,
                           A: IntFunction = demo_A, B: IntFunction = demo_B,
                           D: IntFunction = demo_D) -> dict:
    record = translation_coordinates(motion, n, i, j)
    age = record["age"]
    r = anchor(age)
    x, z = i - r, j - r - 1
    dz = D(z + 1, age) - D(z, age)
    inc_i = 1 - (B(z + 1, age) - B(z, age)) - x * dz
    inc_gap = 2 - ((A(x + 1, age) - A(x, age)) +
                   (B(z + 1, age) - B(z, age)) +
                   (x + 1) * D(z + 1, age) - x * D(z, age))
    increments = {"i": inc_i, "gap": inc_gap}
    if z > x:
        increments["j"] = 1 - (A(x + 1, age) - A(x, age)) - D(z, age)
        require(inc_gap == inc_i + increments["j"] - dz,
                (record, increments, dz))
    expected = increments[motion]
    start_layer = vertical_layer(n, i, j, A, B, D)
    end_n, end_i, end_j = record["end_n_i_j"]
    end_layer = vertical_layer(end_n, end_i, end_j, A, B, D)
    require(end_layer - start_layer == expected,
            (record, start_layer, end_layer, expected))
    record.update({"x": x, "z": z, "vertical_delta": dz,
                   "start_layer": start_layer, "end_layer": end_layer,
                   "numeric_candidate_layer_shift": expected,
                   "gap_identity_checked": z > x})
    return record


def classification_certificate() -> dict:
    positions = unit_squares = rectangles = nonzero_rectangles = 0
    recovered_positions = 0
    examples = []
    wanted = {(0, 3, 5), (1, 3, 5), (2, 4, 6), (7, 8, 10)}
    for age in range(8):
        r = anchor(age)
        tables = recover_vertical_tables(age, vertical_H, 4, 7)
        for name, function in (("A", demo_A), ("B", demo_B), ("D", demo_D)):
            for coordinate, value in tables[name].items():
                require(value == function(coordinate, age),
                        (age, name, coordinate, value, function(coordinate, age)))
        local = {}
        for i in range(r, r + 5):
            for j in range(i + 1, r + 9):
                local[i, j] = j + age + 1
                H = vertical_H(i, j, age)
                x, z = i - r, j - r - 1
                normal = aoti.canonical_decomposition(vertical_H, i, j, age)
                expected = (
                    demo_A(x, age) - demo_A(0, age) + x * demo_D(x, age),
                    demo_A(0, age) + demo_B(z, age),
                    x * (demo_D(z, age) - demo_D(x, age)),
                )
                require((normal["A"], normal["B"], normal["M"], normal["H"]) ==
                        (*expected, H), (age, i, j, normal, expected))
                positions += 1
                recovered_positions += 1
                if (age, i, j) in wanted:
                    examples.append({"n": j + age + 1, "pair_i": i, "pair_j": j,
                                     "age": age, "x": x, "z": z, "H_value": H,
                                     "candidate_layer": i + j - H,
                                     "canonical_normal_form": normal})
        for i, j in local:
            corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
            if all(corner in local for corner in corners):
                z = j - r - 1
                expected = demo_D(z + 1, age) - demo_D(z, age)
                require(aoti.unit_defect(vertical_H, i, j, age) == expected,
                        (age, i, j, expected))
                unit_squares += 1
        xs = sorted({i for i, _ in local})
        ys = sorted({j for _, j in local})
        for ix, i in enumerate(xs):
            for other_i in xs[ix + 1:]:
                for jx, j in enumerate(ys):
                    for other_j in ys[jx + 1:]:
                        corners = ((i, j), (other_i, j), (i, other_j),
                                   (other_i, other_j))
                        if not all(corner in local for corner in corners):
                            continue
                        defect = aoti.rectangle_defect(
                            vertical_H, i, j, other_i, other_j, age)
                        x, other_x = i - r, other_i - r
                        z, other_z = j - r - 1, other_j - r - 1
                        expected = (other_x - x) * (demo_D(other_z, age) -
                                                   demo_D(z, age))
                        require(defect == expected, (age, corners, defect, expected))
                        rectangles += 1
                        nonzero_rectangles += defect != 0
    require((positions, recovered_positions, unit_squares, rectangles) ==
            (240, 240, 144, 840), (positions, unit_squares, rectangles))
    require(0 < nonzero_rectangles < rectangles and len(examples) == 4,
            (nonzero_rectangles, examples))
    return {
        "assumption": "every legal unit-square defect is independent of x",
        "coordinates": "x=i-r>=0, z=j-r-1>=x; legal unit squares have z>=x+1",
        "normal_form": "H=A(x,a)+B(z,a)+xD(z,a)",
        "unit_defect": "delta(z,a)=D(z+1,a)-D(z,a), z>=1",
        "canonical_recovery": (
            "D(0)=D(1)=0; D(z+1)=D(z)+unit_defect(0,z); "
            "S=H-xD; A(x)=S(x,x)-S(0,x); B(z)=S(0,z)"
        ),
        "normalization": "A(0)=0, D(0)=D(1)=0",
        "canonical_A": "A_H(x)=A(x)-A(0)+xD(x)",
        "canonical_B": "B_H(z)=A(0)+B(z)",
        "canonical_M": "M_H(x,z)=x(D(z)-D(x))",
        "rectangle_defect": "(x'-x)(D(z')-D(z))",
        "constant_D_difference_recovers_constant_unit_defect_round128": True,
        "bilinear_round130_is_the_constant_defect_subclass": True,
        "positions_checked": positions,
        "canonical_recoveries_checked": recovered_positions,
        "unit_squares_checked": unit_squares,
        "rectangles_checked": rectangles,
        "nonzero_rectangles_checked": nonzero_rectangles,
        "examples": examples,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def cohort_certificate() -> dict:
    formula_counts = []
    direct_counts = []
    cohort_rows = transitions = 0
    nonarithmetic_example = None
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = aors.overflow_records(n)
        by_age = defaultdict(list)
        for row in rows:
            by_age[row["age"]].append(row)
        require(set(by_age) == {age for age in range(n) if cohort_length(n, age)}, n)
        for age, group in by_age.items():
            group.sort(key=lambda row: row["pair_i"])
            coordinates = [(row["pair_i"], row["pair_j"]) for row in group]
            require(coordinates == cohort_coordinates(n, age), (n, age))
            observed = [vertical_layer(n, i, j) for i, j in coordinates]
            expected = cohort_layers(n, age)
            require(observed == expected, (n, age, observed, expected))
            z = len(observed) - 1
            if z >= 1:
                previous = cohort_layers_z(age, z - 1)
                beta = 1 + demo_B(z - 1, age) - demo_B(z, age)
                rho = demo_D(z, age) - demo_D(z - 1, age)
                require(all(observed[x] - previous[x] == beta - x * rho
                            for x in range(z)), (n, age, observed, previous))
                old_second = second_differences(previous)
                new_second = second_differences(observed)
                require(new_second[:len(old_second)] == old_second and
                        len(new_second) == len(old_second) + (z >= 2),
                        (n, age, old_second, new_second))
                transitions += 1
            seconds = second_differences(observed)
            if nonarithmetic_example is None and any(seconds):
                nonarithmetic_example = {"n": n, "age": age, "layers": observed,
                                         "second_differences": seconds}
            cohort_rows += 1
        formula_counts.append(len(rows))
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct = aors.overflow_records(n, direct=True)
        formula = aors.overflow_records(n)
        require([(r["pair_i"], r["pair_j"], r["age"]) for r in direct] ==
                [(r["pair_i"], r["pair_j"], r["age"]) for r in formula], n)
        require(all(type(r["path_word"]) is str and research.area(r["path_word"]) == 4
                    for r in direct), n)
        direct_counts.append(len(direct))
    require(sum(formula_counts) == 18271 and sum(direct_counts) == 131 and
            cohort_rows == 897, (sum(formula_counts), sum(direct_counts), cohort_rows))
    require(nonarithmetic_example is not None, "demo must produce a non-AP cohort")
    return {
        "cohort_formula": "k_z(x)=2r+1+x+z-A(x)-B(z)-xD(z), 0<=x<=z",
        "old_prefix_transition": (
            "k_z(x)-k_(z-1)(x)=beta(z)-x*rho(z), "
            "beta=1+B(z-1)-B(z), rho=D(z)-D(z-1), 0<=x<z"
        ),
        "rho_is_observed_unit_defect_for_z_at_least_2": "rho(z)=delta(z-1)",
        "second_difference_prefix_theorem": (
            "all old second differences are unchanged; for z>=2 exactly one "
            "new tail second difference is appended"
        ),
        "new_tail_is_unrestricted_by_the_previous_cohort": True,
        "arithmetic_cohorts_are_not_forced": True,
        "formula_orders": [4, FORMULA_MAX_ORDER],
        "formula_cohort_rows": cohort_rows,
        "cohort_transitions_checked": transitions,
        "formula_overflow_positions": sum(formula_counts),
        "formula_path_counts_by_order": formula_counts,
        "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
        "direct_overflow_paths": sum(direct_counts),
        "direct_path_counts_by_order": direct_counts,
        "first_demo_nonarithmetic_cohort": nonarithmetic_example,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def translation_certificate() -> dict:
    formula_counts = {motion: 0 for motion in MOTIONS}
    direct_counts = {motion: 0 for motion in MOTIONS}
    observed = {motion: set() for motion in MOTIONS}
    identities = 0
    for n in range(4, FORMULA_MAX_ORDER):
        for row in aors.overflow_records(n):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                record = translation_evaluation(motion, n, i, j)
                formula_counts[motion] += 1
                identities += record["gap_identity_checked"]
                observed[motion].add(record["numeric_candidate_layer_shift"])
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
                        research.area(end["path_word"]) == 4, (motion, row, end))
                direct_counts[motion] += 1
    require(formula_counts == {"i": 17374, "j": 16507, "gap": 17374}, formula_counts)
    require(direct_counts == {"i": 98, "j": 71, "gap": 98}, direct_counts)
    numeric = [translation_evaluation(motion, 7, 3, 6) for motion in MOTIONS]
    shifts = [row["numeric_candidate_layer_shift"] for row in numeric]
    require(shifts[2] == shifts[0] + shifts[1] - numeric[0]["vertical_delta"], numeric)
    ranges = {motion: [min(observed[motion]), max(observed[motion]), len(observed[motion])]
              for motion in MOTIONS}
    return {
        "T_i_increment": "1-(B(z+1)-B(z))-x(D(z+1)-D(z))",
        "T_j_increment": "1-(A(x+1)-A(x))-D(z)",
        "gap_identity": "Delta_g=Delta_i+Delta_j-delta(z), z>x",
        "formula_translations_checked": formula_counts,
        "formula_total_translations": sum(formula_counts.values()),
        "gap_identities_checked": identities,
        "direct_actual_translations_checked": direct_counts,
        "direct_total_actual_translations": sum(direct_counts.values()),
        "observed_shift_min_max_count": ranges,
        "numeric_records": numeric,
        "numeric_candidate_layer_shifts": shifts,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only the target-free arbitrary-order vertical-curvature witness."""
    classification = classification_certificate()
    cohorts = cohort_certificate()
    translations = translation_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-vertical-curvature-round131-v1",
            "round": 131, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "vertical_curvature_class_completely_parametrized": True,
            "cohort_second_difference_prefix_theorem_proved": True,
            "arithmetic_cohorts_are_not_forced": True,
            "finite_saved_target_audit_in_main_witness": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "main_build_has_no_saved_target_audit": True,
            "isolated_audit_witness": "见证/行运动/面积四越区纵向曲率输运有限审计.json",
            "finite_replay_is_not_the_arbitrary_order_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1", "anchor": "r(a)=max(2,a)", "rule": "k=i+j-H",
            "coordinates": "x=i-r, z=j-r-1, z>=x>=0",
            "vertical_curvature": "unit defect depends only on z and age",
            "normal_form": "H=A(x,a)+B(z,a)+xD(z,a)",
            "unit_defect": "delta(z,a)=D(z+1,a)-D(z,a)",
            "cohort": "k_z(x)=2r+1+x+z-A(x)-B(z)-xD(z)",
        },
        "arbitrary_order_theorems": {
            "vertical_unit_defect_iff_A_B_xD": True,
            "canonical_recovery_and_normalization_proved": True,
            "general_rectangle_defect_formula_proved": True,
            "three_orbit_increment_formulas_proved": True,
            "old_cohort_prefix_changes_by_constant_plus_linear_term": True,
            "old_second_differences_are_preserved": True,
            "one_new_tail_second_difference_is_appended": True,
            "arithmetic_cohorts_are_not_a_necessary_condition": True,
            "actual_target_assignment_follows": False,
        },
        "classification_certificate": classification,
        "cohort_certificate": cohorts,
        "translation_certificate": translations,
        "summary": {
            "formula_orders": FORMULA_MAX_ORDER - 3,
            "formula_cohort_rows": cohorts["formula_cohort_rows"],
            "formula_overflow_positions": cohorts["formula_overflow_positions"],
            "direct_overflow_paths": cohorts["direct_overflow_paths"],
            "cohort_transitions_checked": cohorts["cohort_transitions_checked"],
            "classification_positions_checked": classification["positions_checked"],
            "classification_unit_squares_checked": classification["unit_squares_checked"],
            "classification_rectangles_checked": classification["rectangles_checked"],
            "classification_nonzero_rectangles_checked": classification[
                "nonzero_rectangles_checked"],
            "formula_total_translations": translations["formula_total_translations"],
            "direct_total_actual_translations": translations["direct_total_actual_translations"],
            "numeric_candidate_layer_shifts": translations["numeric_candidate_layer_shifts"],
            "finite_saved_target_audit_in_main_witness": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def explicit_vertical_completion() -> Completion:
    """An explicit finite table used only by the isolated saved-target audit."""
    return {
        0: {"A": (0, 0, 0, 0), "B": (2, 2, 2, 2), "D": (0, 0, 0, 0)},
        1: {"A": (0, 1, 1), "B": (1, 1, -1), "D": (0, 0, 1)},
        2: {"A": (0, 0), "B": (-1, -1), "D": (0, 0)},
    }


def validate_completion(completion: Completion) -> None:
    require(set(completion) == {0, 1, 2}, completion)
    for age, tables in completion.items():
        require(set(tables) == {"A", "B", "D"}, (age, tables))
        lengths = set()
        for name, values in tables.items():
            require(type(values) is tuple and values and
                    all(type(value) is int for value in values), (age, name, values))
            lengths.add(len(values))
        require(len(lengths) == 1, (age, lengths))
    require(completion[1]["D"][2] - completion[1]["D"][1] == 1, completion[1])


def audit_functions(completion: Completion, age: int) -> tuple[IntFunction, IntFunction, IntFunction]:
    tables = completion[age]

    def value(name: str) -> IntFunction:
        def result(coordinate: int, actual_age: int) -> int:
            require(actual_age == age and type(coordinate) is int and
                    0 <= coordinate < len(tables[name]), (name, coordinate, actual_age))
            return tables[name][coordinate]
        return result
    return value("A"), value("B"), value("D")


def audit_layer(n: int, i: int, j: int, completion: Completion) -> int:
    row = aors.overflow_coordinates(n, i, j)
    age = row["age"]
    require(age in completion, (n, i, j, age))
    A, B, D = audit_functions(completion, age)
    return vertical_layer(n, i, j, A, B, D)


def audit_assignment_rows(n: int, completion: Completion) -> list[dict]:
    rows = []
    for row in aors.overflow_records(n, direct=True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        r = anchor(age)
        x, z = i - r, j - r - 1
        A, B, D = audit_functions(completion, age)
        H = vertical_H(i, j, age, A, B, D)
        layer = i + j - H
        require(layer == audit_layer(n, i, j, completion), (n, i, j))
        rows.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                     "x": x, "z": z, "A_value": A(x, age), "B_value": B(z, age),
                     "D_value": D(z, age), "H_value": H, "forced_layer": layer,
                     "path_word": row["path_word"]})
    return rows


def audit_cohorts(completion: Completion) -> dict:
    result = {}
    transitions = []
    for age in sorted(completion):
        A, B, D = audit_functions(completion, age)
        for z in range(len(completion[age]["A"])):
            n = birth_order(age) + z
            layers = cohort_layers_z(age, z, A, B, D)
            result[f"{n}:{age}"] = layers
            if z:
                previous = cohort_layers_z(age, z - 1, A, B, D)
                beta = 1 + B(z - 1, age) - B(z, age)
                rho = D(z, age) - D(z - 1, age)
                differences = [layers[x] - previous[x] for x in range(z)]
                require(differences == [beta - x * rho for x in range(z)],
                        (age, z, differences, beta, rho))
                old_second = second_differences(previous)
                new_second = second_differences(layers)
                require(new_second[:len(old_second)] == old_second,
                        (age, z, old_second, new_second))
                transitions.append({"age": age, "z": z, "order": n,
                                    "previous_layers": previous, "layers": layers,
                                    "beta": beta, "rho_D_minus_previous_D": rho,
                                    "old_prefix_differences": differences,
                                    "old_second_differences": old_second,
                                    "new_second_differences": new_second})
    require(result["4:0"] == [3] and result["5:0"] == [4, 5] and
            result["6:0"] == [5, 6, 7] and result["7:0"] == [6, 7, 8, 9], result)
    require(result["5:1"] == [4] and result["6:1"] == [5, 5] and
            result["7:1"] == [8, 7, 7], result)
    require(result["6:2"] == [6] and result["7:2"] == [7, 8], result)
    return {"layers_by_order_and_age": result, "transitions": transitions}


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit finite saved-target audit; never called by build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = aojr.saved_target_audit(path)
    residual = {int(n): Counter({layer: multiplicity
                                 for layer, multiplicity in rows})
                for n, rows in previous["residual_layers"].items()
                if 4 <= int(n) <= AUDIT_MAX_ORDER}
    expected = {4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
                6: Counter({5: 3, 6: 2, 7: 1}),
                7: Counter({6: 1, 7: 4, 8: 3, 9: 1})}
    require(residual == expected, residual)
    completion = explicit_vertical_completion()
    validate_completion(completion)
    cohorts = audit_cohorts(completion)
    assignments = {n: audit_assignment_rows(n, completion) for n in range(4, 8)}
    for n, rows in assignments.items():
        require(Counter(row["forced_layer"] for row in rows) == residual[n],
                (n, rows, residual[n]))
    flat = [row for n in range(4, 8) for row in assignments[n]]
    require(len(flat) == 19 and len({row["path_word"] for row in flat}) == 19, len(flat))

    A1, B1, D1 = audit_functions(completion, 1)
    audit_H = lambda i, j, age: vertical_H(i, j, age, A1, B1, D1)
    corners = ((2, 4), (3, 4), (2, 5), (3, 5))
    corner_values = [audit_H(i, j, 1) for i, j in corners]
    defect = aoti.unit_defect(audit_H, 2, 4, 1)
    require(corner_values == [1, 2, -1, 1] and defect == 1,
            (corner_values, defect))
    new_triple = cohorts["layers_by_order_and_age"]["7:1"]
    require(new_triple == [8, 7, 7] and second_differences(new_triple) == [1], new_triple)
    ap_third = 2 * new_triple[1] - new_triple[0]
    require(ap_third == 6 and new_triple[2] == 7, (ap_third, new_triple))
    remainder7 = residual[7] - Counter(cohorts["layers_by_order_and_age"]["7:0"])
    require(remainder7 == Counter({7: 3, 8: 2}), remainder7)
    require(Counter(new_triple + cohorts["layers_by_order_and_age"]["7:2"]) == remainder7,
            "the two non-age-zero cohorts exactly fill the old remainder")
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-vertical-curvature-finite-audit-round131-v1",
            "round": 131, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "finite_completion_constructed_through_order_7": True,
            "nonarithmetic_cohort_constructed": True,
            "nonzero_vertical_curvature_constructed": True,
            "round130_order7_parity_obstruction_bypassed": True,
            "completion_beyond_order7_constructed": False,
            "minimum_failure_order_determined": False,
            "arbitrary_order_completion_constructed": False,
            "saved_target_provenance_independently_recomputed": False,
            "actual_individual_target_exponents_identified": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "rule": "H=A(x,a)+B(z,a)+xD(z,a); k=i+j-H",
        "explicit_A_B_D": {str(age): {name: list(values) for name, values in tables.items()}
                           for age, tables in sorted(completion.items())},
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "orders_with_exact_residual_match": [4, 5, 6, 7],
        "path_counts_by_order": {str(n): len(assignments[n]) for n in assignments},
        "total_actual_paths": len(flat),
        "all_19_actual_path_words_are_distinct": True,
        "cohort_certificate": cohorts,
        "low_order_assignments": flat,
        "layer_distributions": {str(n): integer_items(Counter(
            row["forced_layer"] for row in assignments[n])) for n in assignments},
        "round130_obstruction_comparison": {
            "remaining_after_the_same_age0_cohort": integer_items(remainder7),
            "round130_first_and_middle": [8, 7],
            "round130_arithmetic_third_would_be": ap_third,
            "round130_only_arithmetic_triples_at_first8": [[8, 7, 6], [8, 8, 8]],
            "new_age1_cohort": new_triple,
            "new_age2_cohort": cohorts["layers_by_order_and_age"]["7:2"],
            "new_third_layer_is_supported_7_not_6": True,
            "new_cohort_second_difference": 1,
            "new_cohort_is_not_arithmetic": True,
        },
        "actual_nonzero_unit_square": {
            "age": 1, "corners_n_i_j": [[j + 2, i, j] for i, j in corners],
            "corner_H_values": corner_values, "unit_defect": defect,
            "all_four_corners_have_orders_at_most_7": True,
            "vertical_delta_at_z1": completion[1]["D"][2] - completion[1]["D"][1],
            "a_separable_rule_would_have_defect_zero": True,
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
    return {"finite_completions_through_order7": 1, "paths_per_completion": 19,
            "new_age1_order7_cohort": [8, 7, 7],
            "unit_defect": rebuilt["actual_nonzero_unit_square"]["unit_defect"],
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
        print(json.dumps(build_saved_target_audit(args.target_audit), ensure_ascii=False, indent=2))
    elif args.audit_output:
        write_new(build_saved_target_audit(), Path(args.audit_output))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
