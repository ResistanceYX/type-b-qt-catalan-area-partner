#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-127 witness."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区三角域积分.json"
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





def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def validate_domain(i: int, j: int, age: int) -> None:
    require(type(i) is int and type(j) is int and type(age) is int,
            (i, j, age))
    require(age >= 0 and i >= anchor(age) and j > i, (i, j, age))


def value(H, i: int, j: int, age: int) -> int:
    validate_domain(i, j, age)
    result = H(i, j, age)
    require(type(result) is int, (i, j, age, result))
    return result


def rectangle(H, i: int, j: int, other_i: int, other_j: int, age: int) -> int:
    require(i < other_i and j < other_j, (i, j, other_i, other_j))
    return (value(H, i, j, age) - value(H, other_i, j, age)
            - value(H, i, other_j, age) + value(H, other_i, other_j, age))


def unit(H, i: int, j: int, age: int) -> int:
    return rectangle(H, i, j, i + 1, j + 1, age)


def separable(i: int, j: int, age: int) -> int:
    validate_domain(i, j, age)
    return i + 2 * j - 2 * age


def interaction(i: int, j: int, age: int) -> int:
    validate_domain(i, j, age)
    return (i - anchor(age)) * (j - i - 1)


def mixed(i: int, j: int, age: int) -> int:
    return separable(i, j, age) + interaction(i, j, age)


def normal_form(H, i: int, j: int, age: int) -> dict:
    r = anchor(age)
    hij = value(H, i, j, age)
    A = value(H, i, i + 1, age) - value(H, r, i + 1, age)
    B = value(H, r, j, age)
    M = hij - A - B
    require(A + B + M == hij, (i, j, age))
    if i == r:
        require(A == 0 and M == 0, (i, j, age, A, M))
    if j == i + 1:
        require(M == 0, (i, j, age, M))
    if i > r and j > i + 1:
        require(M == rectangle(H, r, i + 1, i, j, age), (i, j, age, M))
    return {"anchor": r, "A": A, "B": B, "M": M, "H": hij}


def layer(n: int, i: int, j: int, H) -> int:
    row = overflow_coordinates(n, i, j)
    require(n == j + row["age"] + 1, (n, i, j, row))
    return i + j - value(H, i, j, row["age"])


def direct_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "overflow_pair_count", "ages", "register_values")}


def normal_form_certificate() -> dict:
    total = zero_total = mixed_total = nonzero = cell_sum = 0
    examples = []
    wanted = {(4, 2, 3), (7, 3, 6), (9, 4, 5), (12, 7, 10)}
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for row in overflow_records(n):
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            require(i >= anchor(age) and j > i and n == j + age + 1,
                    (n, i, j, age))
            zero = normal_form(separable, i, j, age)
            non = normal_form(mixed, i, j, age)
            m = interaction(i, j, age)
            require(zero["M"] == 0 and
                    zero["A"] + zero["B"] == separable(i, j, age),
                    (n, i, j, age, zero))
            require(non["M"] == m and
                    non["A"] + non["B"] + non["M"] == mixed(i, j, age),
                    (n, i, j, age, non))
            total += 1
            zero_total += 1
            mixed_total += 1
            nonzero += m != 0
            cell_sum += m
            if (n, i, j) in wanted:
                examples.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                                 "separable_normal_form": zero,
                                 "mixed_normal_form": non,
                                 "interaction_value": m})
    require((total, zero_total, mixed_total) == (84281, 84281, 84281),
            (total, zero_total, mixed_total))
    require((nonzero, cell_sum) == (79337, 40148200), (nonzero, cell_sum))
    require(len(examples) == len(wanted), examples)
    return {
        "actual_domain": "D(a)={(i,j): i>=max(2,a), j>i}; n=j+a+1",
        "normal_form": (
            "A(i,a)=H(i,i+1,a)-H(r,i+1,a); B(j,a)=H(r,j,a); "
            "M(i,j,a)=H(i,j,a)-A(i,a)-B(j,a), r=max(2,a)"
        ),
        "normalization": "A(r,a)=0; M(r,j,a)=0; M(i,i+1,a)=0",
        "anchored_rectangle": (
            "M(i,j,a)=R_{r,i;i+1,j}H(a) for i>r and j>i+1"
        ),
        "normal_form_is_unique_under_the_stated_normalization": True,
        "zero_defect_converse_on_actual_domain_proved": True,
        "formula_positions_checked": total,
        "zero_defect_separable_reconstructions": zero_total,
        "mixed_reconstructions": mixed_total,
        "positions_with_nonzero_demo_interaction": nonzero,
        "interaction_unit_cell_sum": cell_sum,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "examples": examples,
        "saved_target_read": False,
    }


def unit_square_certificate(direct_orders: list[dict]) -> dict:
    point_orders = {}
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for row in overflow_records(n):
            key = (row["pair_i"], row["pair_j"], row["age"])
            require(key not in point_orders, (key, "duplicate fixed-age point"))
            point_orders[key] = n
    squares = []
    for i, j, age in sorted(point_orders):
        if all(p in point_orders for p in
               ((i, j, age), (i + 1, j, age),
                (i, j + 1, age), (i + 1, j + 1, age))):
            squares.append((i, j, age))
    examples = []
    for i, j, age in squares:
        ds = unit(separable, i, j, age)
        dm = unit(mixed, i, j, age)
        require(ds == 0 and dm == 1, (i, j, age, ds, dm))
        if len(examples) < 3:
            corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
            examples.append({"age": age,
                             "corners_n_i_j": [[point_orders[x, y, age], x, y]
                                               for x, y in corners],
                             "separable_defect": ds, "mixed_defect": dm})
    require(len(squares) == 79337, len(squares))
    direct_total = evaluations = 0
    for order in direct_orders:
        n = order["n"]
        for row in order["records"]:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            normal = normal_form(mixed, i, j, age)
            r = anchor(age)
            total = 0
            if i > r and j > i + 1:
                for u in range(r, i):
                    for v in range(i + 1, j):
                        d = unit(mixed, u, v, age)
                        require(d == 1, (n, i, j, age, u, v, d))
                        total += d
                        evaluations += 1
            require(total == normal["M"] == interaction(i, j, age),
                    (n, i, j, age, total, normal))
            direct_total += 1
    require((direct_total, evaluations) == (131, 422), (direct_total, evaluations))
    return {
        "unit_defect": (
            "delta(u,v,a)=H(u,v,a)-H(u+1,v,a)-H(u,v+1,a)+H(u+1,v+1,a)"
        ),
        "telescoping": (
            "M(i,j,a)=sum_{u=r}^{i-1} sum_{v=i+1}^{j-1} delta(u,v,a), "
            "r=max(2,a), i>r, j>i+1"
        ),
        "demo_separable_unit_defects_are_zero": True,
        "demo_mixed_unit_defects_are_one": True,
        "formula_unit_squares_checked": len(squares),
        "direct_telescoping_positions_checked": direct_total,
        "direct_unit_defect_evaluations": evaluations,
        "examples": examples,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def rectangle_certificate(direct_orders: list[dict]) -> dict:
    points = defaultdict(dict)
    for order in direct_orders:
        for row in order["records"]:
            key = (row["pair_i"], row["pair_j"])
            age = row["age"]
            require(key not in points[age], (key, age, "duplicate point"))
            points[age][key] = row
    count = positive = defect_sum = 0
    examples = []
    for age in sorted(points):
        pts = points[age]
        xs = sorted({i for i, j in pts})
        ys = sorted({j for i, j in pts})
        for i, other_i in itertools.combinations(xs, 2):
            for j, other_j in itertools.combinations(ys, 2):
                corners = ((i, j), (other_i, j), (i, other_j), (other_i, other_j))
                if not all(corner in pts for corner in corners):
                    continue
                ds = rectangle(separable, i, j, other_i, other_j, age)
                dm = rectangle(mixed, i, j, other_i, other_j, age)
                expected = (other_i - i) * (other_j - j)
                require(ds == 0 and dm == expected > 0,
                        (age, corners, ds, dm, expected))
                count += 1
                positive += dm > 0
                defect_sum += dm
                if len(examples) < 3:
                    examples.append({
                        "age": age,
                        "corners_n_i_j": [[pts[corner]["n"], *corner]
                                          for corner in corners],
                        "separable_defect": ds, "mixed_defect": dm,
                        "product_formula": expected,
                    })
    require((count, positive, defect_sum) == (422, 422, 1625),
            (count, positive, defect_sum))
    return {
        "actual_fixed_age_rectangles_checked": count,
        "zero_defects_for_separable_demo": count,
        "positive_defects_for_mixed_demo": positive,
        "mixed_defect_sum": defect_sum,
        "mixed_rectangle_formula": (
            "R_{i,i';j,j'}(A+B+M_0)(a)=(i'-i)(j'-j)"
        ),
        "nonseparability_is_explicit_and_target_free": True,
        "nonzero_defect_assigns_no_target_layer": True,
        "examples": examples,
        "saved_target_read": False,
    }


def actual_record(n: int, i: int, j: int) -> dict:
    matches = [row for row in overflow_records(n, direct=True)
               if (row["pair_i"], row["pair_j"]) == (i, j)]
    require(len(matches) == 1, (n, i, j, len(matches)))
    return matches[0]


def translation_numeric_certificate() -> dict:
    n, i, j = 7, 3, 6
    age = overflow_coordinates(n, i, j)["age"]
    r = anchor(age)
    require((age, r) == (0, 2), (age, r))
    h = value(interaction, i, j, age)
    k = layer(n, i, j, interaction)
    start_word = actual_record(n, i, j)["path_word"]
    records = []
    for motion in MOTIONS:
        if motion == "i":
            nn, ii, jj = n + 1, i, j + 1
            expected = 1 - (i - r)
            formula = "1-(i-r)"
        elif motion == "j":
            require(i + 1 < j, (n, i, j))
            nn, ii, jj = n, i + 1, j
            expected = 2 * i - j - r + 3
            formula = "2*i-j-r+3"
        else:
            nn, ii, jj = n + 1, i + 1, j + 1
            expected = 3 - j + i
            formula = "3-j+i"
        end = overflow_coordinates(nn, ii, jj)
        require(end["age"] == age, (motion, end, age))
        eh = value(interaction, ii, jj, age)
        ek = layer(nn, ii, jj, interaction)
        shift = ek - k
        require(shift == expected, (motion, k, ek, expected))
        records.append({
            "motion": motion, "start_n_i_j": [n, i, j],
            "end_n_i_j": [nn, ii, jj], "age": age, "anchor": r,
            "start_H": h, "end_H": eh, "start_layer": k, "end_layer": ek,
            "candidate_layer_shift": shift, "symbolic_shift": formula,
            "start_word": start_word,
            "end_word": actual_record(nn, ii, jj)["path_word"],
            "actual_start_and_end_paths_checked": True,
        })
    require(h == 2 and k == 7 and
            [row["candidate_layer_shift"] for row in records] == [0, 1, 0], records)
    return {
        "rule": "H=M_0(i,j,a)=(i-r)(j-i-1), r=max(2,a); k=i+j-H",
        "start_n_i_j": [n, i, j], "age": age,
        "records": records,
        "numeric_candidate_layer_shifts": [0, 1, 0],
        "rule_is_not_a_natural_area_partner": True,
        "rule_does_not_fit_or_identify_a_saved_target": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    formula = [formula_order_certificate(n) for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [direct_order_certificate(n) for n in range(4, DIRECT_MAX_ORDER + 1)]
    for f, d in zip(formula, direct):
        require(direct_signature(f) == direct_signature(d),
                (d["n"], "formula/direct domain census"))
    formula_total = sum(row["overflow_pair_count"] for row in formula)
    direct_total = sum(row["overflow_pair_count"] for row in direct)
    require((formula_total, direct_total) == (84281, 131),
            (formula_total, direct_total))
    normal = normal_form_certificate()
    units = unit_square_certificate(direct)
    rectangles = rectangle_certificate(direct)
    numeric = translation_numeric_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-triangular-integrability-round127-v1",
            "round": 127, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "actual_fixed_age_triangular_domain_proved": True,
            "first_row_diagonal_normal_form_proved": True,
            "normal_form_uniqueness_proved": True,
            "zero_defect_converse_on_actual_domain_proved": True,
            "unit_square_telescoping_proved": True,
            "nonzero_mixed_rectangle_rule_constructed": True,
            "arbitrary_order_nonseparable_algebraic_rule_constructed": True,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_position_orders": [4, FORMULA_MAX_ORDER],
            "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_the_arbitrary_order_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1", "anchor": "r(a)=max(2,a)",
            "actual_fixed_age_domain": "D(a)={(i,j): i>=r(a), j>i}; n=j+a+1",
            "general_rule": "k=i+j-H(i,j,a), H arbitrary integer-valued on D(a)",
            "normal_form_A": "A_H(i,a)=H(i,i+1,a)-H(r,i+1,a)",
            "normal_form_B": "B_H(j,a)=H(r,j,a)",
            "normal_form_M": "M_H(i,j,a)=H(i,j,a)-A_H(i,a)-B_H(j,a)",
            "normalization": "A_H(r,a)=0; M_H(r,j,a)=0; M_H(i,i+1,a)=0",
            "anchored_interaction": "M_H(i,j,a)=R_{r,i;i+1,j}H(a)",
            "unit_square_defect": (
                "delta_H(u,v,a)=H(u,v,a)-H(u+1,v,a)-H(u,v+1,a)+H(u+1,v+1,a)"
            ),
            "unit_square_telescoping": (
                "M_H(i,j,a)=sum_{u=r}^{i-1} sum_{v=i+1}^{j-1} delta_H(u,v,a)"
            ),
            "zero_defect_consequence": "M_H=0 and H=A_H+B_H on the actual domain",
            "separable_demo": "S(i,j,a)=i+2j-2a",
            "interaction_demo": "M_0(i,j,a)=(i-r)(j-i-1)",
            "mixed_demo": "H_0=S+M_0",
            "mixed_demo_rectangle_defect": "R(H_0)=(i'-i)(j'-j)",
            "interaction_i_translation": "Delta k=1-(i-r)",
            "interaction_j_translation": "Delta k=2i-j-r+3",
            "interaction_gap_translation": "Delta k=3-j+i",
        },
        "arbitrary_order_theorems": {
            "actual_fixed_age_domain_is_the_stated_shifted_triangle": True,
            "every_H_has_the_normalized_first_row_diagonal_decomposition": True,
            "the_normalized_decomposition_is_unique": True,
            "zero_mixed_rectangles_on_the_actual_domain_imply_additive_separation": True,
            "the_interaction_is_the_sum_of_unit_square_defects": True,
            "an_explicit_nonzero_mixed_rule_exists_at_every_age": True,
            "joint_reading_is_not_equated_with_nonseparability": True,
            "nonzero_mixed_rectangles_do_not_imply_a_natural_or_target_fitting_rule": True,
            "actual_target_assignment_follows": False,
        },
        "formula_orders": formula, "direct_orders": direct,
        "normal_form_certificate": normal,
        "unit_square_certificate": units,
        "rectangle_certificate": rectangles,
        "translation_numeric_certificate": numeric,
        "summary": {
            "formula_orders": len(formula),
            "formula_overflow_positions": formula_total,
            "direct_orders": len(direct), "direct_overflow_paths": direct_total,
            "zero_defect_separable_reconstructions": normal[
                "zero_defect_separable_reconstructions"],
            "mixed_reconstructions": normal["mixed_reconstructions"],
            "formula_positions_with_nonzero_demo_interaction": normal[
                "positions_with_nonzero_demo_interaction"],
            "interaction_unit_cell_sum": normal["interaction_unit_cell_sum"],
            "formula_unit_squares_checked": units["formula_unit_squares_checked"],
            "direct_telescoping_positions_checked": units[
                "direct_telescoping_positions_checked"],
            "direct_unit_defect_evaluations": units["direct_unit_defect_evaluations"],
            "actual_fixed_age_rectangles": rectangles[
                "actual_fixed_age_rectangles_checked"],
            "positive_mixed_rectangle_defects": rectangles[
                "positive_defects_for_mixed_demo"],
            "mixed_rectangle_defect_sum": rectangles["mixed_defect_sum"],
            "numeric_candidate_layer_shifts": numeric["numeric_candidate_layer_shifts"],
            "zero_defect_converse_on_actual_domain_proved": True,
            "nonzero_mixed_rectangle_rule_constructed": True,
            "arbitrary_order_saved_target_completion_constructed": False,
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
        "zero_defect_separable_reconstructions": rebuilt["summary"][
            "zero_defect_separable_reconstructions"],
        "mixed_reconstructions": rebuilt["summary"]["mixed_reconstructions"],
        "formula_positions_with_nonzero_demo_interaction": rebuilt["summary"][
            "formula_positions_with_nonzero_demo_interaction"],
        "formula_unit_squares_checked": rebuilt["summary"]["formula_unit_squares_checked"],
        "direct_overflow_paths": rebuilt["summary"]["direct_overflow_paths"],
        "direct_telescoping_positions_checked": rebuilt["summary"][
            "direct_telescoping_positions_checked"],
        "direct_unit_defect_evaluations": rebuilt["summary"]["direct_unit_defect_evaluations"],
        "actual_fixed_age_rectangles": rebuilt["summary"]["actual_fixed_age_rectangles"],
        "positive_mixed_rectangle_defects": rebuilt["summary"][
            "positive_mixed_rectangle_defects"],
        "mixed_rectangle_defect_sum": rebuilt["summary"]["mixed_rectangle_defect_sum"],
        "numeric_candidate_layer_shifts": rebuilt["summary"]["numeric_candidate_layer_shifts"],
        "exhaustive_actual_path_crosscheck": exhaustive,
        "zero_defect_converse_on_actual_domain_proved": True,
        "project_module_imported": False, "target_file_read": False,
        "solver_used": False, "writes_files": False,
        "nonzero_mixed_rectangle_rule_constructed": True,
        "arbitrary_order_saved_target_completion_constructed": False,
        "actual_target_assignment_identified": False,
        "natural_area_partner_constructed": False,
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
