#!/usr/bin/env python3
"""Standard-library independent replay of both round-128 witnesses.

No project module or saved-target file is read.  The finite target residuals
are explicit audit inputs, not independently recomputed target provenance.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区常单位缺陷.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区常单位缺陷有限审计.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 9
REGISTERS = ("i", "j", "gap")
MOTIONS = REGISTERS


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def validate_pair(i: int, j: int) -> None:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def validate_register(register: str) -> None:
    require(register in REGISTERS, register)


def pair_cells(i: int, j: int) -> frozenset[tuple[int, int]]:
    validate_pair(i, j)
    return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})


def birth_prefix(i: int) -> str:
    require(type(i) is int and i >= 2, i)
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def birth_word(i: int, j: int) -> str:
    validate_pair(i, j)
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    validate_pair(i, j)
    require(type(age) is int and age >= 0, (i, j, age))
    birth = birth_word(i, j)
    if age == 0:
        return birth
    return birth + "EE" + "NE" * (age - 1)


def register_value(register: str, i: int, j: int) -> int:
    validate_register(register)
    validate_pair(i, j)
    if register == "i":
        return i
    if register == "j":
        return j
    return j - i


def stable_pair_count(n: int) -> int:
    validate_order(n)
    return max(n - 5, 0) ** 2 // 4


def overflow_pair_count(n: int) -> int:
    validate_order(n)
    return math.comb(n - 2, 2) - stable_pair_count(n)


def pair_coordinates(n: int, i: int, j: int) -> dict:
    validate_order(n)
    validate_pair(i, j)
    require(j <= n - 1, (n, i, j))
    age = n - j - 1
    margin = i + j - n + 2
    stable = i + j <= n - 2
    overflow = not stable
    require(age >= 0 and overflow == (0 <= age <= i) and
            overflow == (margin >= 1) and margin == i + 1 - age,
            (n, i, j, age, margin, stable))
    return {
        "n": n, "pair_i": i, "pair_j": j, "age": age,
        "overflow_margin": margin, "stable": stable, "overflow": overflow,
    }


def overflow_coordinates(n: int, i: int, j: int) -> dict:
    coordinates = pair_coordinates(n, i, j)
    require(coordinates["overflow"], (n, i, j, "not overflow"))
    return {
        "n": n, "pair_i": i, "pair_j": j, "age": coordinates["age"],
        "overflow_margin": coordinates["overflow_margin"],
        "register_i": i, "register_j": j, "register_gap": j - i,
        "naive_layer": i + j,
    }


def enumerate_paths(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
    result = []

    def visit(x: int, y: int, prefix: str) -> None:
        if len(prefix) == 2 * n:
            result.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return result


def validate_word(n: int, word: str) -> None:
    require(type(n) is int and n >= 1 and isinstance(word, str) and
            len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word))
        if step == "N":
            require(y < 2 * n, (n, word))
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    require(x <= 2 * n and y == 2 * n - x, (n, word, x, y))
    require(area(word) == len(path_cells(word)), (n, word))


def area_word(word: str) -> tuple[int, ...]:
    n = len(word) // 2
    x = y = 0
    values = []
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            values.append(capacity - x)
            y += 1
        else:
            require(step == "E", (word, step))
            x += 1
    return tuple(values)


def area(word: str) -> int:
    return sum(area_word(word))


def path_cells(word: str) -> frozenset[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            require(step == "E" and x < y, (word, step, x, y))
            x += 1
    require(len(word) == 2 * n, (n, word))
    return frozenset(cells)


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
            require(len(word) < 2 * n and x < y,
                    (n, "E step", x, y, previous, new_x))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal,
            (n, result))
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
    validate_order(n)
    order = n - 1
    validate_pair(i, j)
    require(j <= order, (n, i, j))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    result = (2 * n - 2,) + tail
    strict_partition(result)
    require(sum(result) == n * n - 4, (n, i, j, result))
    return result


def decode_shallow_pair(word: str) -> dict:
    n = len(word) // 2
    validate_word(n, word)
    require(area(word) == 4, (n, word))
    cells = path_cells(word)
    require(len(cells) == 4 and (0, 2) not in cells, (n, word, cells))
    rows = sorted({y for _, y in cells})
    require(len(rows) == 4 and rows[:2] == [1, 2], (n, word, rows))
    h = rows[1] - 1
    i, j = rows[-2] - h, rows[-1] - h
    require(h == 1 and cells == pair_cells(i, j), (n, word, cells, i, j))
    return {
        "kind": "shallow_pair", "pair_i": i, "pair_j": j,
        "layer": i + j, "in_stable_range": i + j <= n - 2,
    }


def overflow_records(n: int, *, direct: bool = False) -> list[dict]:
    validate_order(n)
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            coordinates = pair_coordinates(n, i, j)
            if not coordinates["overflow"]:
                continue
            record = overflow_coordinates(n, i, j)
            if direct:
                age = coordinates["age"]
                word = shallow_pair_word(i, j, age)
                partition = cross_pair_target(n, i, j)
                cells = pair_cells(i, j)
                validate_word(n, word)
                require(area(word) == 4 and path_cells(word) == cells and
                        root_filter_partition(n, word) == partition and
                        path_from_partition(n, partition) == word,
                        (n, i, j, word, partition))
                decoded = decode_shallow_pair(word)
                require(decoded["kind"] == "shallow_pair" and
                        (decoded["pair_i"], decoded["pair_j"]) == (i, j) and
                        not decoded["in_stable_range"], (n, i, j, decoded))
                record.update({
                    "path_word": word,
                    "root_filter_partition": list(partition),
                    "area_cells": [list(cell) for cell in sorted(cells)],
                })
            records.append(record)
    require(len(records) == overflow_pair_count(n), (n, len(records)))
    return records




def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def validate_domain(i: int, j: int, age: int) -> None:
    require(type(i) is int and type(j) is int and type(age) is int and
            age >= 0 and i >= anchor(age) and j > i, (i, j, age))


def interaction(i: int, j: int, age: int) -> int:
    validate_domain(i, j, age)
    return (i - anchor(age)) * (j - i - 1)


def demo_A(i: int, age: int) -> int:
    return i * i - 5 * i - 3 * age * i


def demo_B(j: int, age: int) -> int:
    return (age + 1) * j


def demo_c(age: int) -> int:
    return age % 3 - 1


def demo_rule(i: int, j: int, age: int) -> int:
    validate_domain(i, j, age)
    return demo_A(i, age) + demo_B(j, age) + demo_c(age) * interaction(i, j, age)


def normal_form(H, i: int, j: int, age: int) -> dict:
    validate_domain(i, j, age)
    r = anchor(age)
    value = H(i, j, age)
    A = H(i, i + 1, age) - H(r, i + 1, age)
    B = H(r, j, age)
    M = value - A - B
    require(A + B + M == value and type(value) is int, (i, j, age))
    if i == r:
        require(A == 0 and M == 0, (i, j, age))
    if j == i + 1:
        require(M == 0, (i, j, age))
    return {"anchor": r, "A": A, "B": B, "M": M, "H": value}


def rectangle(H, i: int, j: int, other_i: int, other_j: int, age: int) -> int:
    require(i < other_i and j < other_j, (i, j, other_i, other_j))
    values = [H(x, y, age) for x, y in
              ((i, j), (other_i, j), (i, other_j), (other_i, other_j))]
    for x, y in ((i, j), (other_i, j), (i, other_j), (other_i, other_j)):
        validate_domain(x, y, age)
    return values[0] - values[1] - values[2] + values[3]


def unit(H, i: int, j: int, age: int) -> int:
    return rectangle(H, i, j, i + 1, j + 1, age)


def candidate_layer(n: int, i: int, j: int, A, B, c) -> int:
    age = overflow_coordinates(n, i, j)["age"]
    return i + j - A(i, age) - B(j, age) - c(age) * interaction(i, j, age)


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def domain_certificate() -> dict:
    formula_counts = []
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = overflow_records(n)
        for row in rows:
            validate_domain(row["pair_i"], row["pair_j"], row["age"])
            require(n == row["pair_j"] + row["age"] + 1, row)
        formula_counts.append(len(rows))
    direct_counts = []
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct = overflow_records(n, direct=True)
        formula = overflow_records(n)
        require([(r["pair_i"], r["pair_j"], r["age"]) for r in direct] ==
                [(r["pair_i"], r["pair_j"], r["age"]) for r in formula], n)
        require(all(area(row["path_word"]) == 4 for row in direct), n)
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
    points: dict[int, dict[tuple[int, int], int]] = defaultdict(dict)
    for age in range(8):
        r = anchor(age)
        for i in range(r, r + 5):
            for j in range(i + 1, r + 9):
                points[age][i, j] = j + age + 1
    position_count = gauge_count = 0
    examples = []
    wanted = {(0, 3, 5), (1, 3, 5), (2, 4, 6), (7, 8, 10)}
    for age, pts in points.items():
        r = anchor(age)
        for (i, j), n in pts.items():
            value = demo_rule(i, j, age)
            normal = normal_form(demo_rule, i, j, age)
            expected = (demo_A(i, age) - demo_A(r, age),
                        demo_B(j, age) + demo_A(r, age),
                        demo_c(age) * interaction(i, j, age), value)
            require((normal["A"], normal["B"], normal["M"], normal["H"]) == expected,
                    (age, i, j, normal, expected))
            shift = 2 * age - 1
            gauged = (demo_A(i, age) + shift + demo_B(j, age) - shift +
                      demo_c(age) * interaction(i, j, age))
            require(gauged == value and
                    candidate_layer(n, i, j, demo_A, demo_B, demo_c) == i + j - value,
                    (age, i, j))
            gauge_count += 1
            position_count += 1
            if (age, i, j) in wanted:
                examples.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                                 "c_age": demo_c(age), "H_value": value,
                                 "candidate_layer": i + j - value,
                                 "normal_form": normal})
    unit_squares = nonzero_unit_squares = 0
    for age, pts in points.items():
        for i, j in pts:
            corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
            if all(corner in pts for corner in corners):
                defect = unit(demo_rule, i, j, age)
                require(defect == demo_c(age), (age, i, j, defect))
                unit_squares += 1
                nonzero_unit_squares += defect != 0
    rectangles = nonzero_rectangles = 0
    for age, pts in points.items():
        xs = sorted({i for i, _ in pts})
        ys = sorted({j for _, j in pts})
        for i, other_i in itertools.combinations(xs, 2):
            for j, other_j in itertools.combinations(ys, 2):
                corners = ((i, j), (other_i, j), (i, other_j), (other_i, other_j))
                if not all(corner in pts for corner in corners):
                    continue
                defect = rectangle(demo_rule, i, j, other_i, other_j, age)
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
    start = overflow_coordinates(n, i, j)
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
    end = overflow_coordinates(end_n, end_i, end_j)
    require(end["age"] == start["age"] and
            end["naive_layer"] == start["naive_layer"] + naive_shift,
            (motion, start, end))
    return {"motion": motion, "start_n_i_j": [n, i, j],
            "end_n_i_j": [end_n, end_i, end_j], "age": start["age"],
            "naive_layer_shift": naive_shift,
            "M_0_difference_formula": interaction_formula,
            "candidate_layer_shift_formula": layer_formula}


def translation_evaluation(motion: str, n: int, i: int, j: int) -> dict:
    record = translation_coordinates(motion, n, i, j)
    age = record["age"]
    r = anchor(age)
    start_H = demo_rule(i, j, age)
    start_layer = candidate_layer(n, i, j, demo_A, demo_B, demo_c)
    end_n, end_i, end_j = record["end_n_i_j"]
    end_layer = candidate_layer(end_n, end_i, end_j, demo_A, demo_B, demo_c)
    delta_A = demo_A(i + 1, age) - demo_A(i, age) if motion in ("j", "gap") else 0
    delta_B = demo_B(j + 1, age) - demo_B(j, age) if motion in ("i", "gap") else 0
    if motion == "i":
        delta_M = i - r
        naive_shift = 1
    elif motion == "j":
        delta_M = j - 2 * i + r - 2
        naive_shift = 1
    else:
        delta_M = j - i - 1
        naive_shift = 2
    end_H = demo_rule(end_i, end_j, age)
    require(end_H - start_H == delta_A + delta_B + demo_c(age) * delta_M,
            (record, start_H, end_H))
    expected = naive_shift - delta_A - delta_B - demo_c(age) * delta_M
    shift = end_layer - start_layer
    require(shift == expected, (record, shift, expected))
    record.update({"start_H": start_H, "end_H": end_H,
                   "start_layer": start_layer, "end_layer": end_layer,
                   "numeric_A_increment": delta_A, "numeric_B_increment": delta_B,
                   "numeric_c_age": demo_c(age), "numeric_M_0_difference": delta_M,
                   "numeric_candidate_layer_shift": shift})
    return record


def actual_record(n: int, i: int, j: int) -> dict:
    matches = [row for row in overflow_records(n, direct=True)
               if (row["pair_i"], row["pair_j"]) == (i, j)]
    require(len(matches) == 1, (n, i, j, len(matches)))
    return matches[0]


def translation_certificate() -> dict:
    formula_counts = {motion: 0 for motion in MOTIONS}
    direct_counts = {motion: 0 for motion in MOTIONS}
    for n in range(4, FORMULA_MAX_ORDER):
        for row in overflow_records(n):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                translation_evaluation(motion, n, i, j)
                formula_counts[motion] += 1
    for n in range(4, DIRECT_MAX_ORDER):
        for row in overflow_records(n, direct=True):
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
    require(formula_counts == {"i": 17374, "j": 16507, "gap": 17374},
            formula_counts)
    require(direct_counts == {"i": 98, "j": 71, "gap": 98}, direct_counts)
    numeric = [translation_evaluation(motion, 7, 3, 6) for motion in MOTIONS]
    require([r["numeric_candidate_layer_shift"] for r in numeric] == [1, -1, 1], numeric)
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


RESIDUAL = {
    4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
    6: Counter({5: 3, 6: 2, 7: 1}),
    7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
    8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
    9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
}


def audit_c(age: int) -> int:
    return int(age == 0)


def explicit_constant_defect_values() -> tuple[dict, dict]:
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
    require(len(A) == len(B) == 17 and
            max(map(abs, [*A.values(), *B.values()])) == 4, (A, B))
    return A, B


def old_separable_values() -> tuple[dict, dict]:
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
    return A, B


def audit_rule(i: int, j: int, age: int, A: dict, B: dict) -> int:
    validate_domain(i, j, age)
    return A[i, age] + B[j, age] + audit_c(age) * interaction(i, j, age)


def audit_assignment_rows(n: int, A: dict, B: dict) -> list[dict]:
    rows = []
    for row in overflow_records(n, direct=True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        m = interaction(i, j, age)
        H = audit_rule(i, j, age, A, B)
        layer = i + j - H
        rows.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                     "A_i_age": A[i, age], "B_j_age": B[j, age],
                     "c_age": audit_c(age), "M_0_value": m,
                     "H_value": H, "forced_layer": layer,
                     "path_word": row["path_word"]})
    return rows


def build_saved_target_audit() -> dict:
    A, B = explicit_constant_defect_values()
    assignments = {n: audit_assignment_rows(n, A, B) for n in range(4, 10)}
    for n, rows in assignments.items():
        require(Counter(row["forced_layer"] for row in rows) == RESIDUAL[n], n)
    used_A = {(row["pair_i"], row["age"]) for rows in assignments.values() for row in rows}
    used_B = {(row["pair_j"], row["age"]) for rows in assignments.values() for row in rows}
    require(used_A == set(A) and used_B == set(B), (used_A, used_B))
    all_rows = [row for n in assignments for row in assignments[n]]
    require(len(all_rows) == 49 and len({row["path_word"] for row in all_rows}) == 49,
            len(all_rows))
    require(sum(row["M_0_value"] for row in all_rows) == 55 and
            sum(row["M_0_value"] != 0 for row in all_rows) == 19, all_rows)

    old_A, old_B = old_separable_values()
    old = {}
    for n in range(4, 10):
        for row in overflow_records(n, direct=True):
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            layer = i + j - old_A[i, age] - old_B[j, age]
            old[n, i, j, age, row["path_word"]] = layer
        require(Counter(old[n, row["pair_i"], row["pair_j"], row["age"], row["path_word"]]
                        for row in overflow_records(n, direct=True)) == RESIDUAL[n], n)
    require(len(old) == 49, len(old))
    differences = {str(n): 0 for n in assignments}
    for row in all_rows:
        key = (row["n"], row["pair_i"], row["pair_j"], row["age"], row["path_word"])
        differences[str(row["n"])] += row["forced_layer"] != old[key]
    require(differences == {"4": 0, "5": 0, "6": 5, "7": 5, "8": 10, "9": 13},
            differences)

    corners = ((2, 4), (3, 4), (2, 5), (3, 5))
    corner_values = [{"n": j + 1, "pair_i": i, "pair_j": j, "age": 0,
                      "H_value": audit_rule(i, j, 0, A, B),
                      "forced_layer": i + j - audit_rule(i, j, 0, A, B)}
                     for i, j in corners]
    defect = rectangle(lambda i, j, age: audit_rule(i, j, age, A, B), 2, 4, 3, 5, 0)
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
        "residual_layers": {str(n): integer_items(RESIDUAL[n]) for n in sorted(RESIDUAL)},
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


def exhaustive_actual_path_crosscheck(audit: dict) -> dict:
    """Enumerate every actual path at orders 4--9, not only closed formulas."""
    checked = 0
    by_order = {n: set() for n in range(4, 10)}
    for row in audit["low_order_assignments"]:
        by_order[row["n"]].add(row["path_word"])
    for n in range(4, 10):
        found = set()
        for word in enumerate_paths(n):
            if area(word) != 4:
                continue
            try:
                decoded = decode_shallow_pair(word)
            except ReplayError:
                continue
            if not decoded["in_stable_range"]:
                found.add(word)
        require(found == by_order[n], (n, "exhaustive shallow overflow mismatch"))
        checked += len(found)
    require(checked == 49, checked)
    return {"path_orders": [4, 9], "actual_overflow_paths_checked": checked,
            "all_actual_paths_enumerated_not_only_formula_words": True}


def replay(path: Path, audit_path: Path, expected_hash: str | None = None,
           expected_audit_hash: str | None = None) -> dict:
    raw_text = path.read_text(encoding="utf-8")
    audit_text = audit_path.read_text(encoding="utf-8")
    actual_hash = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    audit_hash = hashlib.sha256(audit_text.encode("utf-8")).hexdigest()
    if expected_hash is not None:
        require(actual_hash == expected_hash, (actual_hash, expected_hash))
    if expected_audit_hash is not None:
        require(audit_hash == expected_audit_hash, (audit_hash, expected_audit_hash))
    raw = json.loads(raw_text)
    audit_raw = json.loads(audit_text)
    rebuilt = build_analysis()
    rebuilt_audit = build_saved_target_audit()
    require(raw == rebuilt, "main field-level independent replay mismatch")
    require(audit_raw == rebuilt_audit, "audit field-level independent replay mismatch")
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, sort_keys=True,
                              separators=(",", ":")) + "\n"
    rebuilt_audit_text = json.dumps(rebuilt_audit, ensure_ascii=False, sort_keys=True,
                                    separators=(",", ":")) + "\n"
    require(raw_text == rebuilt_text, "main byte-level independent replay mismatch")
    require(audit_text == rebuilt_audit_text, "audit byte-level independent replay mismatch")
    exhaustive = exhaustive_actual_path_crosscheck(rebuilt_audit)
    comparison = rebuilt_audit["comparison_with_round126_separable_completion"]
    return {
        "witness": str(path), "sha256": actual_hash,
        "audit_witness": str(audit_path), "audit_sha256": audit_hash,
        "field_identical": True, "byte_identical": True,
        "audit_field_identical": True, "audit_byte_identical": True,
        "formula_overflow_positions": rebuilt["summary"]["formula_overflow_positions"],
        "classification_positions_checked": rebuilt["summary"][
            "classification_positions_checked"],
        "classification_unit_squares_checked": rebuilt["summary"][
            "classification_unit_squares_checked"],
        "classification_rectangles_checked": rebuilt["summary"][
            "classification_rectangles_checked"],
        "nonzero_classification_rectangles": rebuilt["summary"][
            "nonzero_classification_rectangles"],
        "formula_total_translations": rebuilt["summary"]["formula_total_translations"],
        "direct_total_actual_translations": rebuilt["summary"][
            "direct_total_actual_translations"],
        "numeric_candidate_layer_shifts": rebuilt["summary"][
            "numeric_candidate_layer_shifts"],
        "finite_audit_paths": rebuilt_audit["total_actual_paths"],
        "finite_audit_rectangle_defect": rebuilt_audit[
            "first_actual_nonzero_rectangle"]["rectangle_defect"],
        "different_individual_layers_total": comparison["different_individual_layers_total"],
        "different_individual_layers_by_order": comparison[
            "different_individual_layers_by_order"],
        "exhaustive_actual_path_crosscheck": exhaustive,
        "constant_unit_defect_class_completely_parametrized": True,
        "finite_nonseparable_saved_target_completion_checked": True,
        "project_module_imported": False, "target_file_read": False,
        "saved_target_provenance_independently_recomputed": False,
        "solver_used": False, "writes_files": False,
        "arbitrary_order_saved_target_completion_constructed": False,
        "actual_target_assignment_identified": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--audit-witness", default=str(DEFAULT_AUDIT_WITNESS))
    parser.add_argument("--sha256")
    parser.add_argument("--audit-sha256")
    args = parser.parse_args()
    try:
        result = replay(Path(args.witness), Path(args.audit_witness),
                        args.sha256, args.audit_sha256)
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
