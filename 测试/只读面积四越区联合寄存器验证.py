#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-126 witness."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合寄存器.json"
FORMULA_MAX_ORDER = 100
DIRECT_MAX_ORDER = 12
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


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values)]


def formula_order_certificate(n: int) -> dict:
    records = overflow_records(n)
    register_values = {}
    for register in REGISTERS:
        values = Counter(register_value(register, row["pair_i"], row["pair_j"])
                         for row in records)
        register_values[register] = integer_items(values)
    ages = Counter(row["age"] for row in records)
    return {
        "n": n, "overflow_pair_count": len(records),
        "overflow_count_matches_round121_closed_form": True,
        "ages": integer_items(ages),
        "register_values": register_values,
        "saved_target_read": False,
    }


def direct_order_certificate(n: int) -> dict:
    records = overflow_records(n, direct=True)
    require(all(len(row["path_word"]) == 2 * n for row in records), n)
    return {
        **formula_order_certificate(n),
        "direct_actual_paths_checked": True,
        "path_partition_inverse_checked": True,
        "deep_rank_decoder_checked": True,
        "records": records,
    }



def validate_age_table(values: dict[tuple[int, int], int]) -> None:
    require(type(values) is dict, values)
    for key, value in values.items():
        require(type(key) is tuple and len(key) == 2 and
                all(type(item) is int for item in key) and key[1] >= 0 and
                type(value) is int, (key, value))


def joint_layer(n: int, i: int, j: int, A: dict, B: dict) -> int:
    row = overflow_coordinates(n, i, j)
    age = row["age"]
    validate_age_table(A)
    validate_age_table(B)
    require((i, age) in A and (j, age) in B, (n, i, j, age))
    return i + j - A[i, age] - B[j, age]


def mixed_rectangle_defect(i: int, j: int, other_i: int, other_j: int,
                           age: int, A: dict, B: dict) -> int:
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
    require(motion in MOTIONS, motion)
    start = overflow_coordinates(n, i, j)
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
    end = overflow_coordinates(end_n, end_i, end_j)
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
    require(motion in MOTIONS, motion)
    records = []
    for row in overflow_records(n, direct=direct):
        i, j = row["pair_i"], row["pair_j"]
        if motion == "j" and i + 1 >= j:
            continue
        record = translation_coordinates(motion, n, i, j)
        if direct:
            start_word = row["path_word"]
            end_word = shallow_pair_word(record["end_i"], record["end_j"],
                                              record["age"])
            end_n = record["end_n"]
            validate_word(end_n, end_word)
            partition = cross_pair_target(end_n, record["end_i"], record["end_j"])
            cells = pair_cells(record["end_i"], record["end_j"])
            require(area(start_word) == area(end_word) == 4 and
                    path_cells(end_word) == cells and
                    path_from_partition(end_n, partition) == end_word and
                    root_filter_partition(end_n, end_word) == partition,
                    (motion, record, start_word, end_word))
            decoded = decode_shallow_pair(end_word)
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


def demo_tables(direct_orders: list[dict]) -> tuple[dict, dict]:
    A = {}
    B = {}
    for order in direct_orders:
        for row in order["records"]:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            A[i, age] = i - 3 * age
            B[j, age] = 2 * j + age
    return A, B


def rectangle_certificate(direct_orders: list[dict]) -> dict:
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
    formula = [formula_order_certificate(n)
               for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [direct_order_certificate(n)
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


def exhaustive_shallow_overflow_check(direct_rows: list[dict]) -> dict:
    """At orders 4--7 enumerate actual paths, not just closed formulas."""
    checked = 0
    for order in direct_rows:
        n = order["n"]
        if n > 7:
            continue
        expected = {row["path_word"] for row in order["records"]}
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
        require(found == expected, (n, "exhaustive shallow overflow mismatch"))
        checked += len(found)
    return {"path_orders": [4, 7], "actual_overflow_paths_checked": checked}


def replay(path: Path, expected_hash: str | None = None) -> dict:
    raw_text = path.read_text(encoding="utf-8")
    actual_hash = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    if expected_hash is not None:
        require(actual_hash == expected_hash, (actual_hash, expected_hash))
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field-level independent replay mismatch")
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, sort_keys=True,
                              separators=(",", ":")) + "\n"
    require(raw_text == rebuilt_text, "byte-level independent replay mismatch")
    exhaustive = exhaustive_shallow_overflow_check(rebuilt["direct_orders"])
    return {
        "witness": str(path), "sha256": actual_hash,
        "field_identical": True, "byte_identical": True,
        "formula_overflow_positions": rebuilt["summary"]["formula_overflow_positions"],
        "formula_joint_coordinate_translations":
            rebuilt["summary"]["formula_joint_coordinate_translations"],
        "formula_total_translations": rebuilt["summary"]["formula_total_translations"],
        "direct_overflow_paths": rebuilt["summary"]["direct_overflow_paths"],
        "direct_joint_coordinate_translations":
            rebuilt["summary"]["direct_joint_coordinate_translations"],
        "direct_total_translations": rebuilt["summary"]["direct_total_translations"],
        "actual_fixed_age_rectangles": rebuilt["summary"]["actual_fixed_age_rectangles"],
        "gauge_paths_checked": rebuilt["summary"]["gauge_paths_checked"],
        "numeric_candidate_layer_shifts": rebuilt["summary"]["numeric_candidate_layer_shifts"],
        "exhaustive_actual_path_crosscheck": exhaustive,
        "project_module_imported": False, "target_file_read": False,
        "solver_used": False, "writes_files": False,
        "arbitrary_order_joint_rule_constructed": False,
        "nonzero_mixed_rectangle_rule_constructed": False,
        "actual_target_assignment_identified": False,
        "original_problem_solved": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    try:
        result = replay(Path(args.witness), args.sha256)
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
