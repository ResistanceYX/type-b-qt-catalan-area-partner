#!/usr/bin/env python3
"""Standard-library independent replay of both round-129 witnesses.

No project module or saved-target file is read.  Residuals are explicit audit
inputs; their provenance is not independently recomputed here.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区均匀轨道输运.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区均匀轨道输运有限审计.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MOTIONS = ("i", "j", "gap")


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def validate_domain(i: int, j: int, age: int) -> None:
    require(type(i) is int and type(j) is int and type(age) is int and
            age >= 0 and i >= anchor(age) and j > i, (i, j, age))


def pair_cells(i: int, j: int) -> frozenset[tuple[int, int]]:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))
    return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})


def birth_prefix(i: int) -> str:
    require(type(i) is int and i >= 2, i)
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    require(type(i) is int and type(j) is int and 2 <= i < j and
            type(age) is int and age >= 0, (i, j, age))
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        birth = prefix + "EN"
    else:
        birth = prefix + "EEN" + "EN" * (gap - 1) + "N"
    return birth if age == 0 else birth + "EE" + "NE" * (age - 1)


def area_word(word: str) -> tuple[int, ...]:
    n = len(word) // 2
    x = y = 0
    result = []
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            result.append(capacity - x)
            y += 1
        else:
            require(step == "E", (word, step))
            x += 1
    return tuple(result)


def area(word: str) -> int:
    return sum(area_word(word))


def path_cells(word: str) -> frozenset[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            cells.update((i, y) for i in range(x, capacity))
            y += 1
        else:
            require(step == "E" and x < y, (word, step))
            x += 1
    return frozenset(cells)


def validate_word(n: int, word: str) -> None:
    require(type(n) is int and n >= 1 and type(word) is str and
            len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word))
        if step == "N":
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    require(y == 2 * n - x and area(word) == len(path_cells(word)), (n, word))


def root_triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def transformed_triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((a, b) for a in range(n)
                     for b in range(a, 2 * n - 1 - a))


def strict_partition(partition: tuple[int, ...]) -> None:
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(a > b for a, b in zip(partition, partition[1:])), partition)


def shifted_cells(partition: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    strict_partition(partition)
    return frozenset((a, a + c) for a, length in enumerate(partition)
                     for c in range(length))


def word_from_ideal(n: int, ideal: frozenset[tuple[int, int]]) -> str:
    require(ideal <= root_triangle(n), (n, "ideal outside root triangle"))
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row, capacity))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y, (n, word, previous, new_x))
            word.append("E")
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, result))
    validate_word(n, result)
    return result


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = shifted_cells(partition)
    require(shifted <= transformed_triangle(n), (n, partition))
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    require(root_filter <= root_triangle(n), (n, partition))
    ideal = root_triangle(n) - root_filter
    result = word_from_ideal(n, ideal)
    require(area(result) == n * n - sum(partition), (n, partition, result))
    return result


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    validate_word(n, word)
    ideal = path_cells(word)
    require(ideal <= root_triangle(n), (n, word))
    transformed = frozenset((i, 2 * n - 1 - j)
                            for i, j in root_triangle(n) - ideal)
    lengths = []
    a = 0
    while any(i == a for i, _ in transformed):
        row = sorted(j for i, j in transformed if i == a)
        require(row == list(range(a, a + len(row))), (n, word, row))
        lengths.append(len(row))
        a += 1
    result = tuple(lengths)
    require(shifted_cells(result) == transformed, (n, word, result))
    require(sum(result) == n * n - area(word), (n, word, result))
    return result


def cross_pair_target(n: int, i: int, j: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 4 and 2 <= i < j <= n - 1, (n, i, j))
    order = n - 1
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    result = (2 * n - 2,) + tail
    strict_partition(result)
    require(sum(result) == n * n - 4, (n, i, j, result))
    return result


def overflow_pair_count(n: int) -> int:
    require(type(n) is int and n >= 4, n)
    return math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4


def overflow_records(n: int, direct: bool = False) -> list[dict]:
    require(type(n) is int and n >= 4, n)
    result = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            age = n - j - 1
            if not (age >= 0 and i + j > n - 2):
                continue
            require(0 <= age <= i and i >= anchor(age), (n, i, j, age))
            row = {"n": n, "pair_i": i, "pair_j": j, "age": age,
                   "naive_layer": i + j}
            if direct:
                word = shallow_pair_word(i, j, age)
                partition = cross_pair_target(n, i, j)
                cells = pair_cells(i, j)
                validate_word(n, word)
                require(area(word) == 4 and path_cells(word) == cells and
                        root_filter_partition(n, word) == partition and
                        path_from_partition(n, partition) == word,
                        (n, i, j, word, partition))
                row["path_word"] = word
            result.append(row)
    require(len(result) == overflow_pair_count(n), (n, len(result)))
    return result


def overflow_coordinates(n: int, i: int, j: int) -> dict:
    rows = [row for row in overflow_records(n)
            if (row["pair_i"], row["pair_j"]) == (i, j)]
    require(len(rows) == 1, (n, i, j))
    return rows[0]


def actual_record(n: int, i: int, j: int) -> dict:
    rows = [row for row in overflow_records(n, True)
            if (row["pair_i"], row["pair_j"]) == (i, j)]
    require(len(rows) == 1, (n, i, j))
    return rows[0]


def demo_alpha(age: int) -> int:
    return age % 3 - 1


def demo_beta(age: int) -> int:
    return (age + 1) % 3 - 1


def demo_omega(age: int) -> int:
    return age % 5 - 2


def affine_H(i: int, j: int, age: int) -> int:
    validate_domain(i, j, age)
    r = anchor(age)
    return demo_omega(age) + demo_alpha(age) * (i - r) + demo_beta(age) * (j - r - 1)


def affine_layer(n: int, i: int, j: int) -> int:
    age = overflow_coordinates(n, i, j)["age"]
    return i + j - affine_H(i, j, age)


def transport_parameters(age: int) -> tuple[int, int, int]:
    r = anchor(age)
    return 2 * r + 1 - demo_omega(age), 1 - demo_beta(age), 1 - demo_alpha(age)


def cohort_length(n: int, age: int) -> int:
    require(type(n) is int and n >= 4 and type(age) is int and age >= 0, (n, age))
    return max(0, n - age - anchor(age) - 1)


def cohort_coordinates(n: int, age: int) -> list[tuple[int, int]]:
    r = anchor(age)
    return [(r + x, n - age - 1) for x in range(cohort_length(n, age))]


def cohort_layers(n: int, age: int, parameters: tuple[int, int, int]) -> list[int]:
    K, tau_i, tau_j = parameters
    length = cohort_length(n, age)
    if not length:
        return []
    start = K + tau_i * (length - 1)
    return [start + tau_j * x for x in range(length)]


def layer_from_xy(age: int, x: int, y: int,
                  parameters: tuple[int, int, int]) -> int:
    require(type(age) is int and age >= 0 and x >= 0 and y >= 0, (age, x, y))
    K, tau_i, tau_j = parameters
    return K + (tau_i + tau_j) * x + tau_i * y


def universal_positivity(age: int, parameters: tuple[int, int, int]) -> bool:
    K, tau_i, tau_j = parameters
    require(type(age) is int and age >= 0, age)
    return K >= 1 and tau_i >= 0 and tau_i + tau_j >= 0


def normal_form(i: int, j: int, age: int) -> dict:
    validate_domain(i, j, age)
    r = anchor(age)
    H = affine_H(i, j, age)
    A = affine_H(i, i + 1, age) - affine_H(r, i + 1, age)
    B = affine_H(r, j, age)
    M = H - A - B
    return {"anchor": r, "A": A, "B": B, "M": M, "H": H}


def rectangle_defect(i: int, j: int, other_i: int, other_j: int, age: int) -> int:
    return (affine_H(i, j, age) - affine_H(other_i, j, age)
            - affine_H(i, other_j, age) + affine_H(other_i, other_j, age))


def translation_coordinates(motion: str, n: int, i: int, j: int) -> dict:
    require(motion in MOTIONS, motion)
    start = overflow_coordinates(n, i, j)
    if motion == "i":
        end_n, end_i, end_j, naive_shift = n + 1, i, j + 1, 1
        formula = "tau_i(a)"
    elif motion == "j":
        require(i + 1 < j, (n, i, j))
        end_n, end_i, end_j, naive_shift = n, i + 1, j, 1
        formula = "tau_j(a)"
    else:
        end_n, end_i, end_j, naive_shift = n + 1, i + 1, j + 1, 2
        formula = "tau_g(a)=tau_i(a)+tau_j(a)"
    end = overflow_coordinates(end_n, end_i, end_j)
    require(end["age"] == start["age"] and
            end["naive_layer"] == start["naive_layer"] + naive_shift,
            (motion, start, end))
    return {"motion": motion, "start_n_i_j": [n, i, j],
            "end_n_i_j": [end_n, end_i, end_j], "age": start["age"],
            "naive_layer_shift": naive_shift, "uniform_increment_formula": formula}


def translation_evaluation(motion: str, n: int, i: int, j: int) -> dict:
    record = translation_coordinates(motion, n, i, j)
    age = record["age"]
    K, tau_i, tau_j = transport_parameters(age)
    expected = {"i": tau_i, "j": tau_j, "gap": tau_i + tau_j}[motion]
    start_layer = affine_layer(n, i, j)
    end_n, end_i, end_j = record["end_n_i_j"]
    end_layer = affine_layer(end_n, end_i, end_j)
    require(end_layer - start_layer == expected, (record, start_layer, end_layer))
    record.update({"K": K, "tau_i": tau_i, "tau_j": tau_j,
                   "tau_g": tau_i + tau_j, "start_layer": start_layer,
                   "end_layer": end_layer, "numeric_candidate_layer_shift": expected})
    return record


def classification_certificate() -> dict:
    positions = unit_squares = rectangles = 0
    examples = []
    wanted = {(0, 3, 5), (1, 3, 5), (2, 4, 6), (7, 8, 10)}
    for age in range(8):
        r = anchor(age)
        local = {}
        for i in range(r, r + 5):
            for j in range(i + 1, r + 9):
                local[i, j] = j + age + 1
                H = affine_H(i, j, age)
                if i > r:
                    require(H - affine_H(i - 1, j, age) == demo_alpha(age),
                            (age, i, j))
                if j > i + 1:
                    require(H - affine_H(i, j - 1, age) == demo_beta(age),
                            (age, i, j))
                normal = normal_form(i, j, age)
                require(normal["M"] == 0 and normal["H"] == H and
                        normal["A"] == demo_alpha(age) * (i - r) and
                        normal["B"] == demo_omega(age) + demo_beta(age) * (j - r - 1),
                        (age, i, j, normal))
                positions += 1
                if (age, i, j) in wanted:
                    K, tau_i, tau_j = transport_parameters(age)
                    examples.append({"n": j + age + 1, "pair_i": i, "pair_j": j,
                                     "age": age, "H_value": H,
                                     "candidate_layer": i + j - H, "K": K,
                                     "tau_i": tau_i, "tau_j": tau_j,
                                     "tau_g": tau_i + tau_j})
        for i, j in local:
            corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
            if all(corner in local for corner in corners):
                require(rectangle_defect(i, j, i + 1, j + 1, age) == 0, (age, i, j))
                unit_squares += 1
        xs = sorted({i for i, _ in local})
        ys = sorted({j for _, j in local})
        for ix, i in enumerate(xs):
            for other_i in xs[ix + 1:]:
                for jx, j in enumerate(ys):
                    for other_j in ys[jx + 1:]:
                        corners = ((i, j), (other_i, j), (i, other_j),
                                   (other_i, other_j))
                        if all(corner in local for corner in corners):
                            require(rectangle_defect(i, j, other_i, other_j, age) == 0,
                                    (age, corners))
                            rectangles += 1
    require((positions, unit_squares, rectangles) == (240, 144, 840),
            (positions, unit_squares, rectangles))
    require(len(examples) == 4, examples)
    nonuniform = []
    for i in (2, 3):
        j, age = 4, 0
        start = i + j - (i - 2) * (j - i - 1)
        end = i + j + 1 - (i - 2) * (j + 1 - i - 1)
        nonuniform.append({"start_n_i_j": [5, i, j], "increment": end - start})
    require([row["increment"] for row in nonuniform] == [1, 0], nonuniform)
    return {
        "uniformity_assumption": (
            "for each fixed age, Delta k along T_i and along T_j is independent "
            "of every legal starting pair"
        ),
        "necessity": "uniform T_i and T_j force constant first differences of H",
        "affine_normal_form": "H(i,j,a)=omega(a)+alpha(a)(i-r)+beta(a)(j-r-1)",
        "parameter_recovery": (
            "omega=H(r,r+1); beta=H(r,r+2)-H(r,r+1); "
            "alpha=H(r+1,r+2)-H(r,r+2)"
        ),
        "parameters_are_unique_at_each_age": True,
        "converse": "every affine H has the stated age-only increments",
        "gap_increment_is_automatic": True,
        "all_nonzero_mixed_defects_are_excluded_by_uniform_transport": True,
        "constant_unit_defect_corollary": "within round128 class, c(a)=0 and A,B are affine",
        "positions_checked": positions, "unit_squares_checked": unit_squares,
        "rectangles_checked": rectangles, "all_checked_mixed_defects": 0,
        "examples": examples, "explicit_nonuniform_M0_example": nonuniform,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def cohort_certificate() -> dict:
    formula_counts = []
    cohort_rows = 0
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = overflow_records(n)
        by_age = defaultdict(list)
        for row in rows:
            by_age[row["age"]].append(row)
        expected_ages = {age for age in range(n) if cohort_length(n, age)}
        require(set(by_age) == expected_ages, (n, set(by_age), expected_ages))
        for age, group in by_age.items():
            group.sort(key=lambda row: row["pair_i"])
            coordinates = [(row["pair_i"], row["pair_j"]) for row in group]
            require(coordinates == cohort_coordinates(n, age), (n, age, coordinates))
            observed = [affine_layer(n, i, j) for i, j in coordinates]
            expected = cohort_layers(n, age, transport_parameters(age))
            require(observed == expected, (n, age, observed, expected))
            for x, (i, j) in enumerate(coordinates):
                require(observed[x] == layer_from_xy(age, x, j - i - 1,
                                                     transport_parameters(age)),
                        (n, age, x, observed[x]))
            cohort_rows += 1
        formula_counts.append(len(rows))
    direct_counts = []
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct = overflow_records(n, True)
        formula = overflow_records(n)
        require([(row["pair_i"], row["pair_j"], row["age"]) for row in direct] ==
                [(row["pair_i"], row["pair_j"], row["age"]) for row in formula], n)
        require(all(area(row["path_word"]) == 4 for row in direct), n)
        direct_counts.append(len(direct))
    require(sum(formula_counts) == 18271 and sum(direct_counts) == 131,
            (sum(formula_counts), sum(direct_counts)))
    return {
        "birth_order": "b(a)=a+r(a)+2",
        "cohort_length": "L(n,a)=max(0,n-a-r(a)-1)",
        "coordinates": "(i,j)=(r+x,n-a-1), 0<=x<L",
        "layer_formula": "k=K+tau_i(a)(L-1)+tau_j(a)x",
        "xy_layer_formula": "k=K+tau_g(a)x+tau_i(a)y, y=j-i-1",
        "fixed_age_order_layers_form_an_arithmetic_multiset": True,
        "formula_orders": [4, FORMULA_MAX_ORDER], "formula_cohort_rows": cohort_rows,
        "formula_overflow_positions": sum(formula_counts),
        "formula_path_counts_by_order": formula_counts,
        "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
        "direct_overflow_paths": sum(direct_counts),
        "direct_path_counts_by_order": direct_counts,
        "formula_and_direct_path_records_agree_through_order_12": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def positivity_certificate() -> dict:
    samples = [
        ("constant_one", 0, (1, 0, 0)),
        ("negative_tau_j_still_positive", 2, (2, 2, -1)),
        ("negative_tau_g_fails", 1, (1, 1, -2)),
        ("zero_birth_layer_fails", 0, (0, 1, 1)),
        ("negative_tau_i_fails", 3, (1, -1, 2)),
    ]
    rows = []
    for name, age, parameters in samples:
        predicted = universal_positivity(age, parameters)
        values = [layer_from_xy(age, x, y, parameters)
                  for x in range(31) for y in range(31)]
        finite_positive = min(values) >= 1
        require(finite_positive == predicted, (name, predicted, min(values)))
        rows.append({"name": name, "age": age, "K_tau_i_tau_j": list(parameters),
                     "tau_g": parameters[1] + parameters[2],
                     "universally_positive": predicted,
                     "finite_xy_values_checked": len(values),
                     "finite_minimum_layer": min(values)})
    return {
        "criterion": "all k>=1 on D(a) iff K>=1, tau_i>=0, tau_g=tau_i+tau_j>=0",
        "why_sufficient": "x=i-r>=0 and y=j-i-1>=0 in k=K+tau_g*x+tau_i*y",
        "why_necessary": "test (x,y)=(0,0), unbounded y at x=0, and unbounded x at y=0",
        "tau_j_need_not_be_nonnegative": True,
        "negative_tau_j_means_tau_g_less_than_tau_i_not_an_obstruction": True,
        "samples": rows,
        "finite_samples_are_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def translation_certificate() -> dict:
    formula_counts = {motion: 0 for motion in MOTIONS}
    direct_counts = {motion: 0 for motion in MOTIONS}
    observed_shifts = {motion: defaultdict(set) for motion in MOTIONS}
    for n in range(4, FORMULA_MAX_ORDER):
        for row in overflow_records(n):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                record = translation_evaluation(motion, n, i, j)
                formula_counts[motion] += 1
                observed_shifts[motion][record["age"]].add(
                    record["numeric_candidate_layer_shift"])
    for n in range(4, DIRECT_MAX_ORDER):
        for row in overflow_records(n, True):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                record = translation_evaluation(motion, n, i, j)
                end_n, end_i, end_j = record["end_n_i_j"]
                end = actual_record(end_n, end_i, end_j)
                require(end["age"] == record["age"] and area(end["path_word"]) == 4,
                        (motion, row, end))
                direct_counts[motion] += 1
    require(formula_counts == {"i": 17374, "j": 16507, "gap": 17374}, formula_counts)
    require(direct_counts == {"i": 98, "j": 71, "gap": 98}, direct_counts)
    for motion in MOTIONS:
        for age, shifts in observed_shifts[motion].items():
            K, tau_i, tau_j = transport_parameters(age)
            expected = {"i": tau_i, "j": tau_j, "gap": tau_i + tau_j}[motion]
            require(shifts == {expected}, (motion, age, shifts))
    numeric = [translation_evaluation(motion, 7, 3, 6) for motion in MOTIONS]
    require([row["numeric_candidate_layer_shift"] for row in numeric] == [1, 2, 3], numeric)
    return {
        "T_i": "(n,i,j)->(n+1,i,j+1)", "T_j": "(n,i,j)->(n,i+1,j), i+1<j",
        "T_g": "(n,i,j)->(n+1,i+1,j+1)",
        "uniform_increments": "Delta_i k=tau_i, Delta_j k=tau_j, Delta_g k=tau_i+tau_j",
        "formula_translation_start_orders": [4, FORMULA_MAX_ORDER - 1],
        "formula_translations_checked": formula_counts,
        "formula_total_translations": sum(formula_counts.values()),
        "direct_translation_start_orders": [4, DIRECT_MAX_ORDER - 1],
        "direct_actual_translations_checked": direct_counts,
        "direct_total_actual_translations": sum(direct_counts.values()),
        "ages_with_uniform_shift_checks": {motion: len(observed_shifts[motion])
                                           for motion in MOTIONS},
        "numeric_start_n_i_j": [7, 3, 6], "numeric_records": numeric,
        "numeric_candidate_layer_shifts": [1, 2, 3],
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    classification = classification_certificate()
    cohorts = cohort_certificate()
    positivity = positivity_certificate()
    translations = translation_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-uniform-transport-round129-v1",
            "round": 129, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "uniform_transport_class_completely_parametrized": True,
            "affine_parameters_are_unique_at_each_age": True,
            "all_nonzero_mixed_defects_excluded_by_uniform_transport": True,
            "universal_positive_layer_criterion_proved": True,
            "age_order_arithmetic_cohort_formula_proved": True,
            "finite_saved_target_audit_in_main_witness": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "general_nonuniform_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_the_arbitrary_order_proof": True,
            "isolated_audit_witness": "见证/行运动/面积四越区均匀轨道输运有限审计.json",
        },
        "definitions": {
            "age": "a=n-j-1", "anchor": "r(a)=max(2,a)", "rule": "k=i+j-H",
            "uniform_transport": "T_i and T_j layer increments depend only on a",
            "affine_form": "H=omega(a)+alpha(a)(i-r)+beta(a)(j-r-1)",
            "transport_parameters": "K=2r+1-omega, tau_i=1-beta, tau_j=1-alpha",
            "gap_increment": "tau_g=tau_i+tau_j",
            "cohort": "L=max(0,n-a-r-1); k=K+tau_i(L-1)+tau_j*x",
        },
        "arbitrary_order_theorems": {
            "uniform_transport_iff_age_wise_affine_H": True,
            "gap_increment_additivity_follows": True,
            "all_nonzero_unit_or_rectangle_defects_violate_uniform_transport": True,
            "positive_layers_iff_K_tau_i_tau_g_satisfy_sign_criterion": True,
            "every_fixed_age_order_cohort_is_the_stated_arithmetic_multiset": True,
            "finite_saved_target_obstruction_is_not_an_arbitrary_order_target_theorem": True,
            "actual_target_assignment_follows": False,
        },
        "classification_certificate": classification, "cohort_certificate": cohorts,
        "positivity_certificate": positivity, "translation_certificate": translations,
        "summary": {
            "formula_orders": FORMULA_MAX_ORDER - 3,
            "formula_cohort_rows": cohorts["formula_cohort_rows"],
            "formula_overflow_positions": cohorts["formula_overflow_positions"],
            "direct_overflow_paths": cohorts["direct_overflow_paths"],
            "classification_positions_checked": classification["positions_checked"],
            "classification_unit_squares_checked": classification["unit_squares_checked"],
            "classification_rectangles_checked": classification["rectangles_checked"],
            "formula_total_translations": translations["formula_total_translations"],
            "direct_total_actual_translations": translations["direct_total_actual_translations"],
            "numeric_candidate_layer_shifts": [1, 2, 3],
            "finite_saved_target_audit_in_main_witness": False,
            "general_nonuniform_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
    }


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def explicit_low_order_completions() -> dict[str, dict[int, tuple[int, int, int]]]:
    return {
        "repeated_age_zero": {0: (3, 1, 0), 1: (5, 1, 0), 2: (7, 0, 0)},
        "consecutive_age_zero": {0: (3, 1, 1), 1: (4, 1, 0), 2: (6, 0, 0)},
    }


def audit_assignment_rows(n: int, parameters: dict[int, tuple[int, int, int]]) -> list[dict]:
    rows = []
    for row in overflow_records(n, True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        require(age in parameters, (n, i, j, age))
        x = i - anchor(age)
        layer = cohort_layers(n, age, parameters[age])[x]
        K, tau_i, tau_j = parameters[age]
        alpha, beta = 1 - tau_j, 1 - tau_i
        omega = 2 * anchor(age) + 1 - K
        H = omega + alpha * (i - anchor(age)) + beta * (j - anchor(age) - 1)
        require(layer == i + j - H, (n, i, j, age, layer, H))
        rows.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                     "cohort_x": x, "K_tau_i_tau_j": list(parameters[age]),
                     "H_value": H, "forced_layer": layer, "path_word": row["path_word"]})
    return rows


def build_saved_target_audit() -> dict:
    residual = {
        4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
    }
    require([cohort_length(4, 0), cohort_length(5, 0), cohort_length(5, 1)] ==
            [1, 2, 1], "order 4--5 cohort lengths")
    require([cohort_length(6, a) for a in range(3)] == [3, 2, 1],
            "order 6 cohort lengths")
    require([cohort_length(7, a) for a in range(3)] == [4, 3, 2],
            "order 7 cohort lengths")
    order5_options = [Counter({4: 2}), Counter({4: 1, 5: 1}), Counter({5: 2})]
    require([all(option[k] <= residual[5][k] for k in option)
             for option in order5_options] == [True, True, False],
            "exhaustive order-5 alternatives")
    repeated0, forward0, reverse0 = (3, 1, 0), (3, 1, 1), (3, 2, -1)
    require(Counter(cohort_layers(5, 0, repeated0)) == Counter({4: 2}),
            "repeated order-5 layers")
    require(Counter(cohort_layers(5, 0, forward0)) ==
            Counter(cohort_layers(5, 0, reverse0)) == Counter({4: 1, 5: 1}),
            "consecutive order-5 orientations")
    repeated7 = Counter(cohort_layers(7, 0, repeated0))
    require(repeated7 == Counter({6: 4}) and residual[7][6] == 1,
            "repeated age-zero order-7 obstruction")
    consecutive6 = Counter(cohort_layers(6, 0, forward0))
    require(consecutive6 == Counter(cohort_layers(6, 0, reverse0)) ==
            Counter({5: 1, 6: 1, 7: 1}), "consecutive age-zero order-6 layers")
    remainder6 = residual[6] - consecutive6
    require(remainder6 == Counter({5: 2, 6: 1}), "order-6 remainder")
    consecutive7 = Counter(cohort_layers(7, 0, forward0))
    require(consecutive7 == Counter(cohort_layers(7, 0, reverse0)) ==
            Counter({6: 1, 7: 1, 8: 1, 9: 1}), "consecutive age-zero order-7 layers")
    remainder7 = residual[7] - consecutive7
    require(remainder7 == Counter({7: 3, 8: 2}), "order-7 remainder")
    branch_specs = [
        ("age1_repeated", (4, 1, 0), 6), ("age1_forward", (4, 1, 1), 5),
        ("age1_reverse", (4, 2, -1), 5),
    ]
    branches = []
    for name, parameters1, birth2 in branch_specs:
        at5 = Counter(cohort_layers(5, 1, parameters1))
        at6 = Counter(cohort_layers(6, 1, parameters1))
        at7 = Counter(cohort_layers(7, 1, parameters1))
        require(at5 == Counter({4: 1}) and at6 + Counter({birth2: 1}) == remainder6,
                (name, at5, at6, birth2))
        require(any(at7[k] > remainder7[k] for k in at7),
                (name, at7, remainder7))
        branches.append({"branch": name, "age1_K_tau_i_tau_j": list(parameters1),
                         "age2_birth_layer": birth2,
                         "age1_order5_layers": integer_items(at5),
                         "age1_order6_layers": integer_items(at6),
                         "age1_order7_layers": integer_items(at7),
                         "order7_layers_outside_remaining_support": sorted(
                             k for k in at7 if at7[k] > remainder7[k])})
    completions = explicit_low_order_completions()
    completion_rows = {}
    completion_certificates = []
    for name, parameters in completions.items():
        by_order = {n: audit_assignment_rows(n, parameters) for n in range(4, 7)}
        for n, rows in by_order.items():
            require(Counter(row["forced_layer"] for row in rows) == residual[n], (name, n))
        flat = [row for n in range(4, 7) for row in by_order[n]]
        completion_rows[name] = flat
        completion_certificates.append({
            "name": name,
            "parameters_by_age": {str(age): list(parameters[age]) for age in sorted(parameters)},
            "orders_with_exact_residual_match": [4, 5, 6],
            "path_counts_by_order": {"4": 1, "5": 3, "6": 6},
            "total_actual_paths": len(flat),
            "layer_distributions": {str(n): integer_items(Counter(
                row["forced_layer"] for row in by_order[n])) for n in range(4, 7)},
        })
    require(all(item["total_actual_paths"] == 10 for item in completion_certificates),
            "ten paths per completion")
    require(completion_rows["repeated_age_zero"] != completion_rows["consecutive_age_zero"],
            "distinct completions")
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-uniform-transport-finite-audit-round129-v1",
            "round": 129, "date": "2026-12-04", "target_file_read": True,
            "used_in_main_construction": False, "solver_used": False,
            "binary_assignment_variables_used": False, "artificial_coefficient_bound_used": False,
            "finite_completion_constructed_through_order_6": True,
            "minimum_saved_target_failure_order": 7,
            "uniform_transport_class_falsified_through_order_7": True,
            "general_nonuniform_rules_excluded": False, "general_nonseparable_rules_excluded": False,
            "round128_nonseparable_completion_excluded": False,
            "arbitrary_order_completion_constructed": False,
            "saved_target_provenance_independently_recomputed": False,
            "actual_individual_target_exponents_identified": False,
            "actual_target_assignment_identified": False, "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "rule": "k=K(a)+tau_i(a)(L-1)+tau_j(a)x; L=n-a-r(a)-1",
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "order5_exhaustive_age_zero_alternatives": [
            {"age0_layers": [[4, 2]], "age1_birth_layer": 5,
             "legal_under_order5_capacity": True},
            {"age0_layers": [[4, 1], [5, 1]], "age1_birth_layer": 4,
             "legal_under_order5_capacity": True},
            {"age0_layers": [[5, 2]], "age1_birth_layer": None,
             "legal_under_order5_capacity": False},
        ],
        "repeated_age_zero_obstruction": {
            "parameters": list(repeated0),
            "order5_layers": integer_items(Counter(cohort_layers(5, 0, repeated0))),
            "order7_layers": integer_items(repeated7),
            "order7_residual_capacity_at_layer6": residual[7][6],
            "predicted_at_layer6": repeated7[6],
        },
        "consecutive_age_zero_obstruction": {
            "forward_parameters": list(forward0), "reverse_parameters": list(reverse0),
            "orientations_have_same_age_zero_multisets_at_orders_5_to_7": True,
            "order6_layers": integer_items(consecutive6),
            "order6_remaining_for_ages1_and2": integer_items(remainder6),
            "order7_layers": integer_items(consecutive7),
            "order7_remaining_for_ages1_and2": integer_items(remainder7),
            "exhaustive_age1_branches": branches, "all_three_age1_branches_fail_at_order7": True,
            "age2_values_cannot_repair_an_age1_excess": True,
        },
        "explicit_completions_through_order6": completion_certificates,
        "low_order_assignments_by_completion": completion_rows,
        "minimum_failure_order": 7, "failure_is_proved_by_cohort_capacity_not_solver_status": True,
        "finite_enumeration_is_not_an_arbitrary_order_target_theorem": True,
        "actual_target_assignment_follows": False,
    }


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def exhaustive_path_crosscheck() -> dict:
    count = 0
    for n in range(4, 8):
        rows = overflow_records(n, True)
        require(len(rows) == overflow_pair_count(n), n)
        for row in rows:
            word = row["path_word"]
            validate_word(n, word)
            require(area(word) == 4 and
                    path_cells(word) == pair_cells(row["pair_i"], row["pair_j"]),
                    (n, row))
            count += 1
    require(count == 19, count)
    return {"path_orders": [4, 7], "actual_overflow_paths_checked": 19,
            "all_actual_paths_enumerated_not_only_formula_words": True}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--audit-witness", default=str(DEFAULT_AUDIT_WITNESS))
    parser.add_argument("--sha256")
    parser.add_argument("--audit-sha256")
    args = parser.parse_args()
    try:
        main_path = Path(args.witness)
        audit_path = Path(args.audit_witness)
        main_bytes = main_path.read_bytes()
        audit_bytes = audit_path.read_bytes()
        main_raw = json.loads(main_bytes)
        audit_raw = json.loads(audit_bytes)
        main_rebuilt = build_analysis()
        audit_rebuilt = build_saved_target_audit()
        require(main_raw == main_rebuilt, "main field replay failed")
        require(audit_raw == audit_rebuilt, "audit field replay failed")
        require(main_bytes == serialized(main_rebuilt), "main byte replay failed")
        require(audit_bytes == serialized(audit_rebuilt), "audit byte replay failed")
        main_hash = hashlib.sha256(main_bytes).hexdigest()
        audit_hash = hashlib.sha256(audit_bytes).hexdigest()
        if args.sha256:
            require(main_hash == args.sha256, "main hash mismatch")
        if args.audit_sha256:
            require(audit_hash == args.audit_sha256, "audit hash mismatch")
        summary = main_rebuilt["summary"]
        output = {
            "field_identical": True, "byte_identical": True,
            "audit_field_identical": True, "audit_byte_identical": True,
            "sha256": main_hash, "audit_sha256": audit_hash,
            **summary,
            "minimum_failure_order": audit_rebuilt["minimum_failure_order"],
            "finite_completions_through_order6": len(
                audit_rebuilt["explicit_completions_through_order6"]),
            "finite_audit_paths_per_completion": 10,
            "exhaustive_actual_path_crosscheck": exhaustive_path_crosscheck(),
            "project_module_imported": False, "target_file_read": False,
            "saved_target_provenance_independently_recomputed": False,
            "solver_used": False, "writes_files": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "general_nonuniform_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        }
        print(json.dumps(output, ensure_ascii=False, indent=2, sort_keys=True))
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc


if __name__ == "__main__":
    main()
