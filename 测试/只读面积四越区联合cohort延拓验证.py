#!/usr/bin/env python3
"""Standard-library independent replay of both round-133 witnesses.

No project module or saved-target file is read. Residuals are explicit audit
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
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合cohort延拓.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合cohort延拓有限审计.json"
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





from collections.abc import Callable
AUDIT_MAX_ORDER = 9
IntFunction = Callable[[int, int], int]
HFunction = Callable[[int, int, int], int]
Tables = dict[str, dict[int, int]]
Completion = dict[int, dict[str, tuple[int, ...]]]


def validate_age(age: int) -> None:
    require(type(age) is int and age >= 0, age)


def validate_xz(x: int, z: int) -> None:
    require(type(x) is int and type(z) is int and x >= 0 and z >= x, (x, z))


def normal_form(i: int, j: int, age: int) -> dict:
    validate_domain(i, j, age)
    r = anchor(age)
    value = vertical_H(i, j, age)
    A = vertical_H(i, i + 1, age) - vertical_H(r, i + 1, age)
    B = vertical_H(r, j, age)
    return {"anchor": r, "A": A, "B": B, "M": value-A-B, "H": value}


def independent_rectangle_defect(H, i: int, j: int, other_i: int, other_j: int, age: int) -> int:
    for x, y in ((i,j),(other_i,j),(i,other_j),(other_i,other_j)):
        validate_domain(x,y,age)
    return H(i,j,age)-H(other_i,j,age)-H(i,other_j,age)+H(other_i,other_j,age)


def independent_unit_defect(H, i: int, j: int, age: int) -> int:
    return independent_rectangle_defect(H,i,j,i+1,j+1,age)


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
    validate_domain(i, j, age)
    r = anchor(age)
    x, z = i - r, j - r - 1
    values = (A(x, age), B(z, age), D(z, age))
    require(all(type(value) is int for value in values), (i, j, age, values))
    return values[0] + values[1] + x * values[2]


def vertical_layer(n: int, i: int, j: int, A: IntFunction = demo_A,
                   B: IntFunction = demo_B, D: IntFunction = demo_D) -> int:
    row = overflow_coordinates(n, i, j)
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
        delta = independent_unit_defect(H, r, r + 1 + z, age)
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





# Round-133 independent joint-extension implementation.
import itertools


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def validate_layers(layers) -> tuple[int, ...]:
    require(type(layers) in (list, tuple) and len(layers) >= 1 and
            all(type(value) is int for value in layers), layers)
    return tuple(layers)


def validate_table(age: int, tables: dict) -> int:
    validate_age(age)
    require(type(tables) is dict and set(tables) == {"A", "B", "D"}, tables)
    lengths = {name: len(values) for name, values in tables.items()}
    require(len(set(lengths.values())) == 1 and lengths["A"] >= 1, lengths)
    for values in tables.values():
        require(type(values) is tuple and
                all(type(value) is int for value in values), tables)
    require(tables["D"][0] == 0, tables)
    return len(tables["A"])


def demo_table(age: int, max_z: int) -> dict:
    return {"A": tuple(demo_A(x, age) for x in range(max_z + 1)),
            "B": tuple(demo_B(z, age) for z in range(max_z + 1)),
            "D": tuple(demo_D(z, age) for z in range(max_z + 1))}


def prescribed_table(age: int, signature: dict) -> dict:
    Z = len(signature["u"]) - 1
    r = anchor(age)
    A = [0]
    if Z:
        A.append(0)
    for center in range(1, Z):
        A.append(2*A[center] - A[center - 1] - signature["c"][center - 1])
    B = [2*r + 1 + z - signature["u"][z] for z in range(Z + 1)]
    D = [0] + [1 - signature["w"][z - 1] for z in range(1, Z + 1)]
    return {"A": tuple(A), "B": tuple(B), "D": tuple(D)}


def layers_at(age: int, z: int, tables: dict) -> list[int]:
    length = validate_table(age, tables)
    require(type(z) is int and 0 <= z < length, (age, z, length))
    r = anchor(age)
    return [2*r + 1 + x + z - tables["A"][x] - tables["B"][z] -
            x*tables["D"][z] for x in range(z + 1)]


def shear_birth_extension(old_layers, beta: int, rho, tail: int) -> dict:
    old = validate_layers(old_layers)
    require(type(beta) is int and type(tail) is int, (beta, tail))
    m = len(old)
    if m == 1:
        require(rho is None, rho)
        layers = (old[0] + beta, tail)
    else:
        require(type(rho) is int, rho)
        layers = tuple(old[x] + beta - x*rho for x in range(m)) + (tail,)
    old_seconds = second_differences(old)
    new_seconds = second_differences(layers)
    require(new_seconds[:len(old_seconds)] == old_seconds, (old, layers))
    require(len(new_seconds) == len(old_seconds) + (1 if m >= 2 else 0), layers)
    return {"layers": layers, "beta": beta, "rho": rho, "tail": tail,
            "new_curvature": new_seconds[-1] if m >= 2 else None}


def extension_from_layers(old_layers, new_layers) -> dict:
    old, new = validate_layers(old_layers), validate_layers(new_layers)
    require(len(new) == len(old) + 1, (old, new))
    beta = new[0] - old[0]
    rho = None if len(old) == 1 else beta - (new[1] - old[1])
    extension = shear_birth_extension(old, beta, rho, new[-1])
    require(extension["layers"] == new, (old, new, extension))
    return extension


def extend_tables(age: int, tables: dict, beta: int, rho, tail: int,
                  newborn_A1=None) -> dict:
    m = validate_table(age, tables)
    old_layers = layers_at(age, m - 1, tables)
    extension = shear_birth_extension(old_layers, beta, rho, tail)
    A, B, D = (list(tables[name]) for name in ("A", "B", "D"))
    B.append(B[-1] + 1 - beta)
    if m == 1:
        if newborn_A1 is None:
            newborn_A1 = A[0]
        require(type(newborn_A1) is int, newborn_A1)
        A.append(newborn_A1)
        new_layers = extension["layers"]
        w1 = new_layers[1] - new_layers[0]
        D.append(1 - w1 - (A[1] - A[0]))
    else:
        curvature = extension["new_curvature"]
        require(type(rho) is int and type(curvature) is int, extension)
        D.append(D[-1] + rho)
        A.append(2*A[-1] - A[-2] - curvature)
    result = {"A": tuple(A), "B": tuple(B), "D": tuple(D)}
    require(validate_table(age, result) == m + 1, result)
    require(layers_at(age, m, result) == list(extension["layers"]), result)
    for z in range(m):
        require(layers_at(age, z, result) == layers_at(age, z, tables), (age, z))
    return result


def joint_extension(previous: dict, parameters: dict) -> dict:
    require(type(previous) is dict and previous and set(previous) == set(parameters),
            (previous, parameters))
    result = {}
    for age in sorted(previous):
        params = parameters[age]
        require(set(params) <= {"beta", "rho", "tail", "newborn_A1"} and
                {"beta", "rho", "tail"} <= set(params), params)
        result[age] = extend_tables(age, previous[age], params["beta"], params["rho"],
                                    params["tail"], params.get("newborn_A1"))
    return result


def active_cohort_count(n: int) -> int:
    validate_order(n)
    return sum(birth_order(age) <= n for age in range(n + 1))


def total_capacity(n: int) -> int:
    validate_order(n)
    return sum(cohort_length(n, age) for age in range(n + 1))


def capacity_recurrence(n: int) -> dict:
    validate_order(n)
    active = active_cohort_count(n)
    births = [age for age in range(n + 2) if birth_order(age) == n + 1]
    require(len(births) <= 1, births)
    newborn = int(bool(births))
    old, new = total_capacity(n), total_capacity(n + 1)
    require(new == old + active + newborn, (n, old, new, active, newborn))
    return {"order": n, "N_n": old, "N_next": new, "C_n": active,
            "new_cohort_at_next_order": newborn,
            "newborn_age": births[0] if births else -1}


def arbitrary_joint_example() -> dict:
    signatures = {
        0: {"u": (3, 4, 5), "w": (1, 0), "c": (2,)},
        1: {"u": (4, 2), "w": (-1,), "c": ()},
        2: {"u": (6,), "w": (), "c": ()},
    }
    before = {age: prescribed_table(age, sig) for age, sig in signatures.items()}
    parameters = {0: {"beta": 2, "rho": -1, "tail": 17},
                  1: {"beta": -3, "rho": 2, "tail": 4},
                  2: {"beta": 5, "rho": None, "tail": -2}}
    after = joint_extension(before, parameters)
    extensions = {}
    for age in sorted(before):
        old = layers_at(age, len(before[age]["A"]) - 1, before[age])
        new = layers_at(age, len(after[age]["A"]) - 1, after[age])
        extension = extension_from_layers(old, new)
        require({key: extension[key] for key in ("beta", "rho", "tail")} ==
                parameters[age], (age, extension))
        require(new[:len(old)] == [old[x] + parameters[age]["beta"] -
                                   x*(parameters[age]["rho"] or 0)
                                   for x in range(len(old))], (age, old, new))
        require(second_differences(new)[:len(second_differences(old))] ==
                second_differences(old), (age, old, new))
        for name in ("A", "B", "D"):
            require(after[age][name][:len(before[age][name])] == before[age][name], age)
        extensions[str(age)] = {key: (list(value) if key == "layers" else value)
                                for key, value in extension.items()}
    return {
        "description": "three independently prescribed signatures and three independent extensions",
        "before_signatures": {str(age): {key: list(values) for key, values in sig.items()}
                              for age, sig in signatures.items()},
        "parameters": {str(age): params for age, params in parameters.items()},
        "before_A_B_D": {str(age): {key: list(values) for key, values in table.items()}
                         for age, table in before.items()},
        "after_A_B_D": {str(age): {key: list(values) for key, values in table.items()}
                        for age, table in after.items()},
        "extensions": extensions,
        "all_old_second_differences_preserved": True,
        "all_old_table_entries_preserved": True,
        "saved_target_read": False,
    }


def formula_and_joint_certificate() -> dict:
    cohorts = transitions = positions = 0
    frozen_values = new_births = 0
    formula_counts, direct_counts, recurrence_rows = [], [], []
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = overflow_records(n)
        groups = defaultdict(list)
        for row in rows:
            groups[row["age"]].append(row)
        expected_ages = [age for age in range(n + 1) if birth_order(age) <= n]
        require(sorted(groups) == expected_ages, (n, sorted(groups), expected_ages))
        require(active_cohort_count(n) == len(groups), n)
        require(total_capacity(n) == len(rows) ==
                sum(cohort_length(n, age) for age in expected_ages), n)
        formula_counts.append(len(rows))
        for age, group in sorted(groups.items()):
            group.sort(key=lambda row: row["pair_i"])
            coordinates = [(row["pair_i"], row["pair_j"]) for row in group]
            require(coordinates == cohort_coordinates(n, age), (n, age))
            require(len(group) == cohort_length(n, age), (n, age))
            z = len(group) - 1
            layers = cohort_layers_z(age, z)
            require(layers == layers_at(age, z, demo_table(age, z)), (n, age))
            positions += len(layers)
            cohorts += 1
            if z == 0:
                continue
            previous = cohort_layers_z(age, z - 1)
            old_tables, new_tables = demo_table(age, z - 1), demo_table(age, z)
            beta = 1 + demo_B(z - 1, age) - demo_B(z, age)
            rho = demo_D(z, age) - demo_D(z - 1, age) if z >= 2 else None
            extension = shear_birth_extension(previous, beta, rho, layers[-1])
            require(extension["layers"] == tuple(layers), (n, age, extension, layers))
            updated = extend_tables(age, old_tables, beta, rho, layers[-1],
                                    demo_A(1, age) if z == 1 else None)
            require(updated == new_tables, (n, age, updated, new_tables))
            old_seconds, new_seconds = second_differences(previous), second_differences(layers)
            require(new_seconds[:len(old_seconds)] == old_seconds, (n, age))
            frozen_values += len(old_seconds)
            if z >= 2:
                new_births += 1
                require(extension["new_curvature"] == new_seconds[-1], (n, age))
            transitions += 1
        if n < FORMULA_MAX_ORDER:
            recurrence = capacity_recurrence(n)
            require(recurrence["N_n"] == len(rows), recurrence)
            recurrence_rows.append(recurrence)
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct, formula = overflow_records(n, True), overflow_records(n)
        require([(r["pair_i"], r["pair_j"], r["age"]) for r in direct] ==
                [(r["pair_i"], r["pair_j"], r["age"]) for r in formula], n)
        require(all(area(r["path_word"]) == 4 for r in direct), n)
        direct_counts.append(len(direct))
    require((cohorts, transitions, positions) == (897, 867, 18271),
            (cohorts, transitions, positions))
    require(sum(direct_counts) == 131, direct_counts)
    return {
        "birth_order_formula": "b(a)=a+max(2,a)+2",
        "cohort_length_formula": "ell(n,a)=max(0,n-b(a)+1)",
        "capacity_formula": "N_n=sum_a ell(n,a)",
        "capacity_recurrence": "N_(n+1)=N_n+C_n+1_{n+1 in b(N)}",
        "shear_formula": "k_x^+=k_x+beta_a-x rho_a on the old prefix",
        "tail_formula": "k_z^+=t_a",
        "new_curvature_formula": "c_(z-1)^+=t_a-2k_(z-1)^++k_(z-2)^+ for z>=2",
        "table_updates": {
            "B": "B_a(z)=B_a(z-1)+1-beta_a",
            "D": "D_a(z)=D_a(z-1)+rho_a for z>=2",
            "A": "A_a(z)=2A_a(z-1)-A_a(z-2)-c_(z-1)^+ for z>=2",
            "newborn_z1": "choose A_a(1); D_a(1)=1-w_1-(A_a(1)-A_a(0))",
        },
        "formula_orders": [4, FORMULA_MAX_ORDER],
        "formula_cohort_rows": cohorts,
        "joint_transitions_checked": transitions,
        "formula_overflow_positions": positions,
        "old_frozen_curvatures_checked": frozen_values,
        "new_tail_births_checked": new_births,
        "formula_path_counts_by_order": formula_counts,
        "capacity_recurrences_checked": len(recurrence_rows),
        "capacity_recurrence_first": recurrence_rows[0],
        "capacity_recurrence_last": recurrence_rows[-1],
        "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
        "direct_overflow_paths": sum(direct_counts),
        "direct_path_counts_by_order": direct_counts,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    certificate = formula_and_joint_certificate()
    example = arbitrary_joint_example()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-joint-cohort-extension-round133-v1",
            "round": 133, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "joint_affine_shear_and_tail_birth_proved": True,
            "table_update_equivalence_proved": True,
            "different_ages_form_a_cartesian_product_without_global_capacity": True,
            "cohort_birth_and_capacity_recurrence_proved": True,
            "finite_saved_target_audit_in_main_witness": False,
            "order9_saved_target_completion_in_main_witness": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "main_build_has_no_saved_target_audit": True,
            "isolated_audit_witness": "见证/行运动/面积四越区联合cohort延拓有限审计.json",
            "finite_replay_is_not_the_arbitrary_order_proof": True,
        },
        "arbitrary_order_theorems": {
            "old_prefix_is_exactly_an_affine_shear": True,
            "old_curvatures_freeze_and_at_most_one_new_curvature_is_born": True,
            "A_B_D_updates_are_equivalent_to_the_layer_extension": True,
            "independent_age_choices_give_a_cartesian_product_before_global_capacity": True,
            "global_residual_multiplicities_only_couple_ages_afterwards": True,
            "at_most_one_cohort_is_born_at_each_order": True,
            "actual_target_assignment_follows": False,
        },
        "formula_and_joint_certificate": certificate,
        "arbitrary_joint_example": example,
        "summary": {
            "formula_orders": FORMULA_MAX_ORDER - 3,
            "formula_cohort_rows": certificate["formula_cohort_rows"],
            "joint_transitions_checked": certificate["joint_transitions_checked"],
            "formula_overflow_positions": certificate["formula_overflow_positions"],
            "capacity_recurrences_checked": certificate["capacity_recurrences_checked"],
            "direct_overflow_paths": certificate["direct_overflow_paths"],
            "arbitrary_joint_example_ages": 3,
            "finite_saved_target_audit_in_main_witness": False,
            "order9_completion_count_in_main_witness": 0,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def validate_residual(residual: Counter[int]) -> None:
    require(type(residual) is Counter and residual and
            all(type(layer) is int and type(value) is int and value > 0
                for layer, value in residual.items()), residual)


def options_for_previous(old_layers, residual: Counter[int]) -> list[dict]:
    old = validate_layers(old_layers)
    validate_residual(residual)
    support, m = sorted(residual), len(old)
    options = {}
    if m == 1:
        for first in support:
            beta = first - old[0]
            for tail in support:
                candidate = shear_birth_extension(old, beta, None, tail)
                layers = candidate["layers"]
                counts = Counter(layers)
                if all(counts[layer] <= residual[layer] for layer in counts):
                    options[layers] = candidate
    else:
        for first in support:
            beta = first - old[0]
            for second in support:
                rho = beta - (second - old[1])
                prefix = tuple(old[x] + beta - x*rho for x in range(m))
                if prefix[0] != first or prefix[1] != second or any(
                        value not in residual for value in prefix):
                    continue
                for tail in support:
                    candidate = shear_birth_extension(old, beta, rho, tail)
                    layers = candidate["layers"]
                    require(layers[:m] == prefix, candidate)
                    counts = Counter(layers)
                    if all(counts[layer] <= residual[layer] for layer in counts):
                        options[layers] = candidate
    return [options[layers] for layers in sorted(options)]


def enumerate_joint_completions(options: dict, residual: Counter[int]) -> list[tuple]:
    require(set(options) == {0, 1, 2, 3}, options)
    validate_residual(residual)
    ages, solutions = sorted(options), []
    def visit(index: int, remaining: Counter[int], chosen: list) -> None:
        if index == len(ages):
            if all(remaining[layer] == 0 for layer in residual):
                solutions.append(tuple(chosen))
            return
        for candidate in options[ages[index]]:
            counts = Counter(candidate["layers"])
            if any(counts[layer] > remaining[layer] for layer in counts):
                continue
            next_remaining = Counter(remaining)
            next_remaining.subtract(counts)
            chosen.append(candidate)
            visit(index + 1, next_remaining, chosen)
            chosen.pop()
    visit(0, Counter(residual), [])
    return solutions


def independent_cartesian_count(options: dict, residual: Counter[int]) -> int:
    count = 0
    for chosen in itertools.product(*(options[age] for age in sorted(options))):
        combined = Counter()
        for candidate in chosen:
            combined.update(candidate["layers"])
        if combined == residual:
            count += 1
    return count


def solution_key(solution: tuple) -> tuple:
    return tuple(candidate["layers"] for candidate in solution)


def curvature_triple(solution: tuple) -> tuple:
    values = tuple(solution[age]["new_curvature"] for age in range(3))
    require(all(type(value) is int for value in values), values)
    return values


def restore_completion(previous: dict, solution: tuple) -> dict:
    return {age: extend_tables(age, previous[age], solution[age]["beta"],
                               solution[age]["rho"], solution[age]["tail"])
            for age in range(4)}


def plain_candidate(candidate: dict) -> dict:
    return {"layers": list(candidate["layers"]), "beta": candidate["beta"],
            "rho": candidate["rho"], "tail": candidate["tail"],
            "new_curvature": candidate["new_curvature"],
            "multiplicities": integer_items(Counter(candidate["layers"]))}


def plain_completion(completion: dict) -> dict:
    return {str(age): {name: list(values) for name, values in tables.items()}
            for age, tables in sorted(completion.items())}


def previous_completion() -> dict:
    return {
        0: {"A": (0, 0, 0, 0, 0), "B": (2, 2, 2, 2, 2), "D": (0, 0, 0, 0, 0)},
        1: {"A": (0, 1, 1, 1), "B": (1, 1, -1, -1), "D": (0, 0, 1, 0)},
        2: {"A": (0, 0, 2), "B": (-1, -1, 0), "D": (0, 0, -1)},
        3: {"A": (0,), "B": (-3,), "D": (0,)},
    }


def validate_audit_completion(completion: dict) -> None:
    require(set(completion) == {0, 1, 2, 3}, completion)
    expected_lengths = {0: 6, 1: 5, 2: 4, 3: 2}
    previous = previous_completion()
    for age, tables in completion.items():
        require(validate_table(age, tables) == expected_lengths[age], (age, tables))
        for name in ("A", "B", "D"):
            require(tables[name][:len(previous[age][name])] == previous[age][name], age)
        require(tables["A"][0] == 0 and tables["D"][0] == 0, (age, tables))
        if age == 3:
            require(tables["A"][1] == tables["A"][0], (age, tables))


def order_nine_layers(completion: dict) -> dict:
    result = {}
    for age, tables in completion.items():
        z = len(tables["A"]) - 1
        require(birth_order(age) + z == 9, (age, z))
        result[str(age)] = layers_at(age, z, tables)
    return result


def explicit_audit_residuals() -> dict:
    return {4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
            6: Counter({5: 3, 6: 2, 7: 1}),
            7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
            8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
            9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1})}


def audit_assignment_rows(n: int, completion: dict) -> list[dict]:
    rows = []
    for row in overflow_records(n, True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        require(age in completion, (n, i, j, age))
        r = anchor(age)
        x, z = i - r, j - r - 1
        tables = completion[age]
        A, B, D = tables["A"][x], tables["B"][z], tables["D"][z]
        H = A + B + x*D
        rows.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                     "x": x, "z": z, "A_value": A, "B_value": B,
                     "D_value": D, "H_value": H, "forced_layer": i + j - H,
                     "path_word": row["path_word"]})
    return rows


def build_saved_target_audit() -> dict:
    """Exhaustive order-nine saved-target audit; never called by build_analysis."""
    residual = explicit_audit_residuals()
    target9 = residual[9]
    previous = previous_completion()
    previous_layers = {age: layers_at(age, len(tables["A"]) - 1, tables)
                       for age, tables in previous.items()}
    expected_previous = {0: [7, 8, 9, 10, 11], 1: [9, 9, 10, 11],
                         2: [7, 9, 9], 3: [10]}
    require(previous_layers == expected_previous, previous_layers)
    options = {age: options_for_previous(previous_layers[age], target9)
               for age in range(4)}
    option_counts = {age: len(options[age]) for age in range(4)}
    require(option_counts == {0: 14, 1: 27, 2: 66, 3: 34}, option_counts)
    product_size = math.prod(option_counts.values())
    require(product_size == 848232, product_size)

    solutions = enumerate_joint_completions(options, target9)
    cartesian_count = independent_cartesian_count(options, target9)
    require(len(solutions) == 940 and cartesian_count == len(solutions),
            (len(solutions), cartesian_count))
    triples = sorted({curvature_triple(solution) for solution in solutions})
    require(len(triples) == 417, len(triples))
    used = {age: {solution[age]["layers"] for solution in solutions} for age in range(4)}
    used_counts = {age: len(used[age]) for age in range(4)}
    require(used_counts == {0: 14, 1: 21, 2: 41, 3: 28}, used_counts)

    canonical_solution = min(solutions, key=solution_key)
    expected_canonical = ((10, 11, 12, 13, 14, 8), (11, 11, 12, 13, 8),
                          (8, 11, 12, 11), (11, 12))
    require(solution_key(canonical_solution) == expected_canonical,
            solution_key(canonical_solution))
    require(curvature_triple(canonical_solution) == (-7, -6, -2),
            curvature_triple(canonical_solution))
    expected_alternative = ((10, 11, 12, 13, 14, 8), (11, 11, 12, 13, 8),
                            (8, 11, 12, 12), (11, 11))
    alternatives = [solution for solution in solutions
                    if solution_key(solution) == expected_alternative]
    require(len(alternatives) == 1 and
            curvature_triple(alternatives[0]) == (-7, -6, -1), alternatives)
    alternative_solution = alternatives[0]
    canonical = restore_completion(previous, canonical_solution)
    alternative = restore_completion(previous, alternative_solution)
    validate_audit_completion(canonical)
    validate_audit_completion(alternative)
    canonical_layers = order_nine_layers(canonical)
    alternative_layers = order_nine_layers(alternative)
    require(canonical_layers == {str(age): list(layers)
                                 for age, layers in enumerate(expected_canonical)},
            canonical_layers)
    require(alternative_layers == {str(age): list(layers)
                                   for age, layers in enumerate(expected_alternative)},
            alternative_layers)
    require(Counter(itertools.chain.from_iterable(canonical_layers.values())) == target9 and
            Counter(itertools.chain.from_iterable(alternative_layers.values())) == target9,
            "order-nine cohort residual mismatch")

    assignments = {n: audit_assignment_rows(n, canonical) for n in range(4, 10)}
    alternative_assignments = {n: audit_assignment_rows(n, alternative)
                               for n in range(4, 10)}
    for n in range(4, 10):
        require(Counter(row["forced_layer"] for row in assignments[n]) == residual[n],
                (n, "canonical"))
        require(Counter(row["forced_layer"] for row in alternative_assignments[n]) == residual[n],
                (n, "alternative"))
    flat = [row for n in range(4, 10) for row in assignments[n]]
    require(len(flat) == 49 and len({row["path_word"] for row in flat}) == 49, len(flat))
    require(len(assignments[9]) == 17, len(assignments[9]))

    used_candidates = {age: [candidate for candidate in options[age]
                             if candidate["layers"] in used[age]] for age in range(4)}
    parameter_census = {}
    curvature_census = {}
    for age in range(4):
        candidates = used_candidates[age]
        parameter_census[str(age)] = {
            "beta_values": sorted({candidate["beta"] for candidate in candidates}),
            "rho_values": sorted({candidate["rho"] for candidate in candidates
                                  if candidate["rho"] is not None}),
            "new_first_entry_values": sorted({candidate["layers"][0]
                                              for candidate in candidates}),
            "tail_values": sorted({candidate["tail"] for candidate in candidates}),
        }
        if age < 3:
            curvature_census[str(age)] = sorted({candidate["new_curvature"]
                                                 for candidate in candidates})
    pair_counts = {age: len({(candidate["beta"], candidate["rho"])
                             for candidate in used_candidates[age]})
                   for age in range(3)}
    require(pair_counts == {0: 3, 1: 5, 2: 10} and
            len(parameter_census["3"]["new_first_entry_values"]) == 6,
            (pair_counts, parameter_census))
    expected_curvatures = {
        "0": [-7, -4, -3, -2, -1, 0, 1, 2, 3, 4],
        "1": [-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4],
        "2": [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    }
    require(curvature_census == expected_curvatures, curvature_census)

    return {
        "metadata": {
            "witness_kind": "area-four-overflow-joint-cohort-extension-finite-audit-round133-v1",
            "round": 133, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "finite_support_forced_by_exact_residual_matching": True,
            "round132_table_preserved_as_a_strict_prefix": True,
            "finite_completion_constructed_through_order_9": True,
            "total_actual_paths_per_selected_completion_through_order9": 49,
            "order9_paths_added": 17,
            "ordered_joint_completions_at_order9": 940,
            "distinct_new_birth_curvature_triples": 417,
            "all_848232_cartesian_candidates_checked_without_pruning": True,
            "recursive_and_full_cartesian_counts_agree": True,
            "capacity_does_not_identify_birth_curvature": True,
            "completion_beyond_order9_constructed": False,
            "minimum_failure_order_determined": False,
            "arbitrary_order_completion_constructed": False,
            "saved_target_provenance_independently_recomputed": False,
            "actual_individual_target_exponents_identified": False,
            "actual_target_assignment_identified": False,
            "canonical_completion_is_the_saved_target_choice": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "finite_problem": {
            "old_order": 8, "new_order": 9,
            "old_layers_by_age": {str(age): layers for age, layers in previous_layers.items()},
            "new_residual_support": sorted(target9),
            "candidate_generation": "p,q,t range over the residual support; beta and rho are then forced",
            "no_bound_on_beta_rho_tail_or_curvature_beyond_exact_support": True,
            "ordered_ages": [0, 1, 2, 3],
            "scope": "only extensions preserving the complete round-132 order-eight table",
            "not_a_count_of_the_whole_vertical_curvature_class": True,
        },
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "candidate_counts_by_age": {str(age): option_counts[age] for age in range(4)},
        "used_candidate_counts_by_age": {str(age): used_counts[age] for age in range(4)},
        "cartesian_product_size": product_size,
        "recursive_exact_completion_count": len(solutions),
        "independent_full_cartesian_exact_completion_count": cartesian_count,
        "distinct_new_birth_curvature_triple_count": len(triples),
        "distinct_new_birth_curvature_triples": [list(values) for values in triples],
        "candidate_census": {str(age): [plain_candidate(candidate) for candidate in options[age]]
                             for age in range(4)},
        "used_parameter_census": parameter_census,
        "new_birth_curvature_values_in_some_completion": curvature_census,
        "canonical_completion": {
            "selection": "lexicographic minimum of the four ordered layer lists",
            "solution": [plain_candidate(candidate) for candidate in canonical_solution],
            "new_birth_curvature_triple": list(curvature_triple(canonical_solution)),
            "explicit_A_B_D": plain_completion(canonical),
            "order9_layers": canonical_layers,
            "order9_second_differences": {age: second_differences(layers)
                                          for age, layers in canonical_layers.items()},
        },
        "alternative_completion": {
            "selection": "prescribed alternative with a different age-2 tail birth",
            "solution": [plain_candidate(candidate) for candidate in alternative_solution],
            "new_birth_curvature_triple": list(curvature_triple(alternative_solution)),
            "explicit_A_B_D": plain_completion(alternative),
            "order9_layers": alternative_layers,
            "order9_second_differences": {age: second_differences(layers)
                                          for age, layers in alternative_layers.items()},
        },
        "orders_with_exact_residual_match": [4, 5, 6, 7, 8, 9],
        "path_counts_by_order": {str(n): len(assignments[n]) for n in assignments},
        "total_actual_paths_per_selected_completion": len(flat),
        "all_49_actual_path_words_are_distinct": True,
        "low_order_assignments_for_canonical_completion": flat,
        "order9_assignments_for_alternative_completion": alternative_assignments[9],
        "layer_distributions": {str(n): integer_items(Counter(
            row["forced_layer"] for row in assignments[n])) for n in assignments},
        "finite_completion_is_not_a_natural_statistic": True,
        "order10_or_arbitrary_order_extension_is_not_constructed": True,
        "actual_target_assignment_follows": False,
    }




def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def all_dyck_words(n: int) -> list[str]:
    words = []
    def visit(prefix: str, x: int, y: int) -> None:
        if len(prefix) == 2*n:
            if y == 2*n - x:
                words.append(prefix)
            return
        if y < 2*n:
            visit(prefix + "N", x, y + 1)
        if x < y:
            visit(prefix + "E", x + 1, y)
    visit("", 0, 0)
    return words


def exhaustive_path_crosscheck() -> dict:
    checked = 0
    for n in range(4, 10):
        expected_rows = overflow_records(n, True)
        expected = {row["path_word"]: row for row in expected_rows}
        cell_map = {path_cells(word): word for word in expected}
        found = set()
        for word in all_dyck_words(n):
            validate_word(n, word)
            if area(word) == 4 and path_cells(word) in cell_map:
                found.add(word)
                require(cell_map[path_cells(word)] == word, (n, word))
        require(found == set(expected), (n, len(found), len(expected)))
        for word, row in expected.items():
            require(path_cells(word) == pair_cells(row["pair_i"], row["pair_j"]), (n, row))
            partition = cross_pair_target(n, row["pair_i"], row["pair_j"])
            require(root_filter_partition(n, word) == partition and
                    path_from_partition(n, partition) == word, (n, word))
        checked += len(found)
    require(checked == 49, checked)
    return {"path_orders": [4, 9], "actual_overflow_paths_checked": 49,
            "order9_actual_overflow_paths_checked": 17,
            "all_type_B_Dyck_words_enumerated": True,
            "closed_form_words_recovered_by_exhaustive_area4_search": True,
            "path_partition_bijection_checked_for_every_record": True}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--audit-witness", default=str(DEFAULT_AUDIT_WITNESS))
    parser.add_argument("--sha256")
    parser.add_argument("--audit-sha256")
    args = parser.parse_args()
    try:
        main_path, audit_path = Path(args.witness), Path(args.audit_witness)
        main_bytes, audit_bytes = main_path.read_bytes(), audit_path.read_bytes()
        main_raw, audit_raw = json.loads(main_bytes), json.loads(audit_bytes)
        main_rebuilt, audit_rebuilt = build_analysis(), build_saved_target_audit()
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
        output = {
            "field_identical": True, "byte_identical": True,
            "audit_field_identical": True, "audit_byte_identical": True,
            "sha256": main_hash, "audit_sha256": audit_hash,
            **main_rebuilt["summary"],
            "finite_completions_at_order9": 940,
            "distinct_birth_curvature_triples": 417,
            "cartesian_candidates_checked": 848232,
            "recursive_and_full_cartesian_counts_agree": True,
            "finite_audit_paths_per_selected_completion": 49,
            "order9_paths_added": 17,
            "canonical_and_alternative_birth_curvature_triples": [[-7, -6, -2], [-7, -6, -1]],
            "exhaustive_actual_path_crosscheck": exhaustive_path_crosscheck(),
            "project_module_imported": False, "target_file_read": False,
            "saved_target_provenance_independently_recomputed": False,
            "solver_used": False, "writes_files": False,
            "order10_or_arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        }
        print(json.dumps(output, ensure_ascii=False, indent=2, sort_keys=True))
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc


if __name__ == "__main__":
    main()
