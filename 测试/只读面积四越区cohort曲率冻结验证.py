#!/usr/bin/env python3
"""Standard-library independent replay of both round-132 witnesses.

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
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区cohort曲率冻结.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区cohort曲率冻结有限审计.json"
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
AUDIT_MAX_ORDER = 7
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



# Round-132 independent cohort-signature implementation.
def validate_signature(signature: dict[str, tuple[int, ...]]) -> int:
    require(type(signature) is dict and set(signature) == {"u", "w", "c"}, signature)
    for values in signature.values():
        require(type(values) is tuple and all(type(v) is int for v in values), signature)
    Z = len(signature["u"]) - 1
    require(Z >= 0 and len(signature["w"]) == Z and
            len(signature["c"]) == max(0, Z - 1), signature)
    return Z


def cohort_signature(age: int, Z: int, A=demo_A, B=demo_B, D=demo_D) -> dict:
    validate_age(age)
    require(type(Z) is int and Z >= 0, Z)
    r = anchor(age)
    a0 = A(0, age)
    u = tuple(2*r + 1 + z - a0 - B(z, age) for z in range(Z + 1))
    w = tuple(1 - (A(1, age) - a0) - D(z, age) for z in range(1, Z + 1))
    c = tuple(-A(x + 1, age) + 2*A(x, age) - A(x - 1, age)
              for x in range(1, Z))
    ans = {"u": u, "w": w, "c": c}
    validate_signature(ans)
    return ans


def signature_from_tables(age: int, tables: dict) -> dict:
    require(set(tables) == {"A", "B", "D"}, tables)
    lengths = {len(tables[name]) for name in tables}
    require(len(lengths) == 1, lengths)
    Z = len(tables["A"]) - 1
    require(Z >= 0, Z)
    for values in tables.values():
        require(set(values) == set(range(Z + 1)), values)
    A, B, D = tables["A"], tables["B"], tables["D"]
    r = anchor(age)
    ans = {
        "u": tuple(2*r + 1 + z - A[0] - B[z] for z in range(Z + 1)),
        "w": tuple(1 - A[1] + A[0] - D[z] for z in range(1, Z + 1)),
        "c": tuple(-A[x + 1] + 2*A[x] - A[x - 1] for x in range(1, Z)),
    }
    validate_signature(ans)
    return ans


def layers_from_signature(age: int, z: int, signature: dict) -> list[int]:
    validate_age(age)
    Z = validate_signature(signature)
    require(type(z) is int and 0 <= z <= Z, (z, Z))
    if z == 0:
        return [signature["u"][0]]
    ans = [signature["u"][z], signature["u"][z] + signature["w"][z - 1]]
    for center in range(1, z):
        ans.append(2*ans[center] - ans[center - 1] + signature["c"][center - 1])
    return ans


def tables_from_signature(age: int, signature: dict) -> dict:
    validate_age(age)
    Z = validate_signature(signature)
    r = anchor(age)
    A = {0: 0}
    if Z:
        A[1] = 0
    for center in range(1, Z):
        A[center + 1] = 2*A[center] - A[center - 1] - signature["c"][center - 1]
    B = {z: 2*r + 1 + z - signature["u"][z] for z in range(Z + 1)}
    D = {0: 0}
    for z in range(1, Z + 1):
        D[z] = 1 - signature["w"][z - 1]
    ans = {"A": A, "B": B, "D": D}
    require(signature_from_tables(age, ans) == signature, (age, signature, ans))
    return ans


def canonical_H(x: int, z: int, age: int, signature: dict) -> int:
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))
    tables = tables_from_signature(age, signature)
    require(z < len(tables["A"]), (x, z, signature))
    return tables["A"][x] + tables["B"][z] + x*tables["D"][z]


def prescribed_signature_example() -> dict:
    return {"u": (3, 4, 5, 6, 7), "w": (1, 0, -1, 2), "c": (2, -3, 5)}


def window_certificate() -> dict:
    positions = scalars = cohorts = births = 0
    for age in range(8):
        sig = cohort_signature(age, 12)
        tables = tables_from_signature(age, sig)
        a0 = demo_A(0, age)
        slope = demo_A(1, age) - a0
        for z in range(13):
            cohorts += 1
            require(layers_from_signature(age, z, sig) == cohort_layers_z(age, z), (age, z))
            for x in range(z + 1):
                require(tables["A"][x] == demo_A(x, age) - a0 - x*slope, (age, x, z))
                require(tables["B"][z] == demo_B(z, age) + a0, (age, z))
                require(tables["D"][z] == (0 if z == 0 else demo_D(z, age) + slope),
                        (age, z))
                require(canonical_H(x, z, age, sig) ==
                        demo_A(x, age) + demo_B(z, age) + x*demo_D(z, age), (age, x, z))
                positions += 1
        scalars += sum(map(len, sig.values()))
        births += len(sig["c"])
    prescribed = prescribed_signature_example()
    tables = tables_from_signature(0, prescribed)
    require(signature_from_tables(0, tables) == prescribed, tables)
    layers = [layers_from_signature(0, z, prescribed) for z in range(5)]
    require(layers[-1] == [7, 9, 13, 14, 20], layers)
    return {
        "window": "ages 0..7, z=0..12",
        "triangular_positions_checked": positions,
        "cohorts_reconstructed": cohorts,
        "signature_scalars_checked": scalars,
        "distinct_birth_curvatures_checked": births,
        "signature_scalars_per_age_at_Z12": 36,
        "triangular_positions_per_age_at_Z12": 91,
        "canonical_gauge": "A(0)=A(1)=0, D(0)=0",
        "gauge_A": "A_can(x)=A(x)-A(0)-x(A(1)-A(0))",
        "gauge_B": "B_can(z)=B(z)+A(0)",
        "gauge_D": "D_can(z)=D(z)+A(1)-A(0) for z>=1; D_can(0)=0",
        "arbitrary_prescribed_signature": {k: list(v) for k, v in prescribed.items()},
        "arbitrary_prescribed_cohorts": layers,
        "every_signature_gives_a_vertical_curvature_rule": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def frozen_shape_certificate() -> dict:
    cohorts = transitions = positions = curvature_values = 0
    frozen_values = births = 0
    formula_counts = []
    first_nonarithmetic = demo_signature = None
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = overflow_records(n)
        groups = defaultdict(list)
        for row in rows:
            groups[row["age"]].append(row)
        formula_counts.append(len(rows))
        for age, group in sorted(groups.items()):
            group.sort(key=lambda row: row["pair_i"])
            coordinates = [(row["pair_i"], row["pair_j"]) for row in group]
            require(coordinates == cohort_coordinates(n, age), (n, age))
            z = len(group) - 1
            sig = cohort_signature(age, z)
            layers = cohort_layers_z(age, z)
            require(layers_from_signature(age, z, sig) == layers, (n, age))
            seconds = second_differences(layers)
            require(seconds == list(sig["c"]), (n, age, seconds, sig))
            tables = tables_from_signature(age, sig)
            for x, (i, j) in enumerate(coordinates):
                H = tables["A"][x] + tables["B"][z] + x*tables["D"][z]
                require(H == vertical_H(i, j, age), (n, age, x, z, H))
            if z:
                previous = cohort_layers_z(age, z - 1)
                old_sig = cohort_signature(age, z - 1)
                beta = 1 + demo_B(z - 1, age) - demo_B(z, age)
                rho = demo_D(z, age) - demo_D(z - 1, age)
                diffs = [layers[x] - previous[x] for x in range(z)]
                require(diffs == [beta - x*rho for x in range(z)], (n, age, diffs))
                require(sig["u"][z] - old_sig["u"][z - 1] == beta, (n, age, "u"))
                if z >= 2:
                    require(sig["w"][z - 1] - old_sig["w"][z - 2] == -rho, (n, age, "w"))
                    require(len(sig["c"]) == len(old_sig["c"]) + 1, (n, age, "birth"))
                    births += 1
                require(sig["c"][:len(old_sig["c"])] == old_sig["c"], (n, age, "prefix"))
                old_seconds = second_differences(previous)
                require(seconds[:len(old_seconds)] == old_seconds, (n, age))
                frozen_values += len(old_seconds)
                transitions += 1
            if first_nonarithmetic is None and any(seconds):
                first_nonarithmetic = {"n": n, "age": age, "layers": layers,
                                       "second_differences": seconds,
                                       "u_z": sig["u"][z], "w_z": sig["w"][z - 1]}
            if n == 6 and age == 0:
                demo_signature = {k: list(v) for k, v in sig.items()}
                require(demo_signature == {"u": [5, 5, 7], "w": [1, 1], "c": [-2]},
                        demo_signature)
            cohorts += 1
            positions += len(layers)
            curvature_values += len(seconds)
    direct_counts = []
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct = overflow_records(n, True)
        formula = overflow_records(n)
        require([(r["pair_i"], r["pair_j"], r["age"]) for r in direct] ==
                [(r["pair_i"], r["pair_j"], r["age"]) for r in formula], n)
        require(all(area(r["path_word"]) == 4 for r in direct), n)
        direct_counts.append(len(direct))
    require((cohorts, transitions, positions) == (897, 867, 18271),
            (cohorts, transitions, positions))
    require(sum(direct_counts) == 131 and first_nonarithmetic is not None and
            demo_signature is not None, direct_counts)
    return {
        "definitions": {
            "u_z": "k_z(0)",
            "w_z": "k_z(1)-k_z(0), z>=1",
            "c_x": "k_z(x+1)-2k_z(x)+k_z(x-1), fixed for every z>=x+1",
        },
        "reconstruction": (
            "k_z(0)=u_z; k_z(1)=u_z+w_z; "
            "k_z(x+1)=2k_z(x)-k_z(x-1)+c_x for 1<=x<z"
        ),
        "boundary_transport": (
            "u_z-u_(z-1)=beta(z); w_z-w_(z-1)=-rho(z) for z>=2"
        ),
        "curvature_birth": "for z>=2 exactly c_(z-1) is appended and then remains fixed",
        "formula_orders": [4, FORMULA_MAX_ORDER],
        "formula_cohort_rows": cohorts,
        "cohort_transitions_checked": transitions,
        "formula_overflow_positions": positions,
        "canonical_H_positions_checked": positions,
        "second_difference_values_checked": curvature_values,
        "old_frozen_values_checked_across_transitions": frozen_values,
        "new_birth_curvatures_checked": births,
        "formula_path_counts_by_order": formula_counts,
        "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
        "direct_overflow_paths": sum(direct_counts),
        "direct_path_counts_by_order": direct_counts,
        "first_demo_nonarithmetic_cohort": first_nonarithmetic,
        "demo_signature_through_order6_age0": demo_signature,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    shape = frozen_shape_certificate()
    window = window_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-frozen-cohort-curvature-round132-v1",
            "round": 132, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "cohort_curvature_freezing_proved": True,
            "two_boundary_reconstruction_proved": True,
            "signature_presentation_is_if_and_only_if": True,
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
            "isolated_audit_witness": "见证/行运动/面积四越区cohort曲率冻结有限审计.json",
            "finite_replay_is_not_the_arbitrary_order_proof": True,
        },
        "arbitrary_order_theorems": {
            "second_differences_freeze_at_birth": True,
            "first_entry_and_first_step_determine_the_whole_cohort": True,
            "u_w_c_reconstructs_every_A_B_xD_rule": True,
            "every_u_w_c_signature_gives_an_A_B_xD_rule": True,
            "canonical_cohort_gauge_recovers_the_same_H": True,
            "u_and_w_have_affine_boundary_transport": True,
            "nonarithmetic_shapes_can_persist_without_changing_curvature": True,
            "actual_target_assignment_follows": False,
        },
        "frozen_shape_certificate": shape,
        "window_certificate": window,
        "summary": {
            "formula_orders": FORMULA_MAX_ORDER - 3,
            "formula_cohort_rows": shape["formula_cohort_rows"],
            "cohort_transitions_checked": shape["cohort_transitions_checked"],
            "formula_overflow_positions": shape["formula_overflow_positions"],
            "direct_overflow_paths": shape["direct_overflow_paths"],
            "second_difference_values_checked": shape["second_difference_values_checked"],
            "old_frozen_values_checked_across_transitions": shape[
                "old_frozen_values_checked_across_transitions"],
            "new_birth_curvatures_checked": shape["new_birth_curvatures_checked"],
            "window_triangular_positions_checked": window["triangular_positions_checked"],
            "window_signature_scalars_checked": window["signature_scalars_checked"],
            "finite_saved_target_audit_in_main_witness": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def round131_completion() -> dict:
    return {
        0: {"A": (0, 0, 0, 0), "B": (2, 2, 2, 2), "D": (0, 0, 0, 0)},
        1: {"A": (0, 1, 1), "B": (1, 1, -1), "D": (0, 0, 1)},
        2: {"A": (0, 0), "B": (-1, -1), "D": (0, 0)},
    }


def explicit_frozen_completion() -> dict:
    return {
        0: {"A": (0, 0, 0, 0, 0), "B": (2, 2, 2, 2, 2), "D": (0, 0, 0, 0, 0)},
        1: {"A": (0, 1, 1, 1), "B": (1, 1, -1, -1), "D": (0, 0, 1, 0)},
        2: {"A": (0, 0, 2), "B": (-1, -1, 0), "D": (0, 0, -1)},
        3: {"A": (0,), "B": (-3,), "D": (0,)},
    }


def validate_completion(completion: dict) -> None:
    require(set(completion) == {0, 1, 2, 3}, completion)
    lengths = {0: 5, 1: 4, 2: 3, 3: 1}
    old = round131_completion()
    for age, tables in completion.items():
        require(set(tables) == {"A", "B", "D"}, tables)
        for name, values in tables.items():
            require(type(values) is tuple and len(values) == lengths[age] and
                    all(type(v) is int for v in values), (age, name, values))
        if age < 3:
            for name in ("A", "B", "D"):
                require(tables[name][:len(old[age][name])] == old[age][name], (age, name))
    require(completion[1]["D"][2] - completion[1]["D"][1] == 1 and
            completion[1]["D"][3] - completion[1]["D"][2] == -1, completion[1])


def audit_functions(completion: dict, age: int) -> tuple:
    tables = completion[age]
    def value(name: str):
        def result(coordinate: int, actual_age: int) -> int:
            require(actual_age == age and type(coordinate) is int and
                    0 <= coordinate < len(tables[name]), (name, coordinate, actual_age))
            return tables[name][coordinate]
        return result
    return value("A"), value("B"), value("D")


def audit_assignment_rows(n: int, completion: dict) -> list[dict]:
    ans = []
    for row in overflow_records(n, True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        require(age in completion, (n, i, j, age))
        r = anchor(age)
        x, z = i - r, j - r - 1
        A, B, D = audit_functions(completion, age)
        H = vertical_H(i, j, age, A, B, D)
        ans.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                    "x": x, "z": z, "A_value": A(x, age), "B_value": B(z, age),
                    "D_value": D(z, age), "H_value": H, "forced_layer": i + j - H,
                    "path_word": row["path_word"]})
    return ans


def audit_cohorts(completion: dict) -> dict:
    layers_by_key, signatures_by_key, transitions = {}, {}, []
    for age in sorted(completion):
        A, B, D = audit_functions(completion, age)
        for z in range(len(completion[age]["A"])):
            n = birth_order(age) + z
            layers = cohort_layers_z(age, z, A, B, D)
            sig = cohort_signature(age, z, A, B, D)
            require(layers_from_signature(age, z, sig) == layers, (age, z))
            require(second_differences(layers) == list(sig["c"]), (age, z))
            key = f"{n}:{age}"
            layers_by_key[key] = layers
            signatures_by_key[key] = {name: list(values) for name, values in sig.items()}
            if z:
                previous = cohort_layers_z(age, z - 1, A, B, D)
                old_sig = cohort_signature(age, z - 1, A, B, D)
                beta = 1 + B(z - 1, age) - B(z, age)
                rho = D(z, age) - D(z - 1, age)
                diffs = [layers[x] - previous[x] for x in range(z)]
                require(diffs == [beta - x*rho for x in range(z)], (age, z))
                require(sig["u"][z] - old_sig["u"][z - 1] == beta, (age, z, "u"))
                if z >= 2:
                    require(sig["w"][z - 1] - old_sig["w"][z - 2] == -rho, (age, z, "w"))
                old_seconds = second_differences(previous)
                new_seconds = second_differences(layers)
                require(new_seconds[:len(old_seconds)] == old_seconds, (age, z))
                transitions.append({"age": age, "z": z, "order": n,
                                    "previous_layers": previous, "layers": layers,
                                    "beta": beta, "rho": rho,
                                    "old_prefix_differences": diffs,
                                    "old_second_differences": old_seconds,
                                    "new_second_differences": new_seconds,
                                    "new_tail_curvature": new_seconds[-1] if z >= 2 else None})
    expected8 = {"8:0": [7, 8, 9, 10, 11], "8:1": [9, 9, 10, 11],
                 "8:2": [7, 9, 9], "8:3": [10]}
    for key, layers in expected8.items():
        require(layers_by_key[key] == layers, (key, layers_by_key[key]))
    require(layers_by_key["7:1"] == [8, 7, 7] and
            second_differences(layers_by_key["7:1"]) == [1], layers_by_key)
    require(second_differences(layers_by_key["8:1"]) == [1, 0], layers_by_key)
    return {"layers_by_order_and_age": layers_by_key,
            "signatures_by_order_and_age": signatures_by_key, "transitions": transitions}


def build_saved_target_audit() -> dict:
    residual = {4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
                6: Counter({5: 3, 6: 2, 7: 1}),
                7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
                8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2})}
    completion = explicit_frozen_completion()
    validate_completion(completion)
    cohorts = audit_cohorts(completion)
    assignments = {n: audit_assignment_rows(n, completion) for n in range(4, 9)}
    for n, rows in assignments.items():
        require(Counter(row["forced_layer"] for row in rows) == residual[n], n)
    flat = [row for n in range(4, 9) for row in assignments[n]]
    require(len(flat) == 32 and len({row["path_word"] for row in flat}) == 32, len(flat))
    A1, B1, D1 = audit_functions(completion, 1)
    H = lambda i, j, age: vertical_H(i, j, age, A1, B1, D1)
    old_corners = ((2, 4), (3, 4), (2, 5), (3, 5))
    old_values = [H(i, j, 1) for i, j in old_corners]
    old_defect = independent_unit_defect(H, 2, 4, 1)
    new_corners = ((2, 5), (3, 5), (2, 6), (3, 6))
    new_values = [H(i, j, 1) for i, j in new_corners]
    new_defect = independent_unit_defect(H, 2, 5, 1)
    require(old_values == [1, 2, -1, 1] and old_defect == 1, (old_values, old_defect))
    require(new_values == [-1, 1, -1, 0] and new_defect == -1, (new_values, new_defect))
    layers = cohorts["layers_by_order_and_age"]
    require(Counter(layers["8:0"] + layers["8:1"] + layers["8:2"] + layers["8:3"]) ==
            residual[8], "order-eight residual")
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-frozen-cohort-curvature-finite-audit-round132-v1",
            "round": 132, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "round131_table_preserved_as_a_strict_prefix": True,
            "finite_completion_constructed_through_order_8": True,
            "total_actual_paths_through_order8": 32, "order8_paths_added": 13,
            "old_age1_curvature_1_remains_frozen_at_order8": True,
            "nonconstant_vertical_curvature_at_orders7_and8": True,
            "completion_beyond_order8_constructed": False,
            "minimum_failure_order_determined": False,
            "arbitrary_order_completion_constructed": False,
            "saved_target_provenance_independently_recomputed": False,
            "actual_individual_target_exponents_identified": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "rule": "H=A(x,a)+B(z,a)+xD(z,a); cohorts obey frozen-curvature reconstruction",
        "explicit_A_B_D": {str(age): {name: list(values) for name, values in tables.items()}
                           for age, tables in sorted(completion.items())},
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "orders_with_exact_residual_match": [4, 5, 6, 7, 8],
        "path_counts_by_order": {str(n): len(assignments[n]) for n in assignments},
        "total_actual_paths": len(flat), "all_32_actual_path_words_are_distinct": True,
        "cohort_certificate": cohorts, "low_order_assignments": flat,
        "layer_distributions": {str(n): integer_items(Counter(
            row["forced_layer"] for row in assignments[n])) for n in assignments},
        "order8_frozen_shape": {
            "age0": {"layers": layers["8:0"], "second_differences": [0, 0, 0]},
            "age1": {"layers": layers["8:1"], "second_differences": [1, 0],
                     "old_c1": 1, "new_c2": 0},
            "age2": {"layers": layers["8:2"], "second_differences": [-2], "new_c1": -2},
            "age3": {"layers": layers["8:3"], "second_differences": []},
            "age1_order7_c1": 1,
            "age1_order8_c1": second_differences(layers["8:1"])[0],
            "the_old_curvature_did_not_change": True,
        },
        "nonconstant_unit_curvature": {
            "age": 1,
            "old_order6_to7_corners_n_i_j": [[j + 2, i, j] for i, j in old_corners],
            "old_corner_H_values": old_values, "old_unit_defect": old_defect,
            "new_order7_to8_corners_n_i_j": [[j + 2, i, j] for i, j in new_corners],
            "new_corner_H_values": new_values, "new_unit_defect": new_defect,
            "successive_defects_are_1_and_minus1": True,
            "not_the_constant_curvature_round130_subclass": True,
        },
        "finite_completion_is_not_a_natural_statistic": True,
        "order9_or_arbitrary_order_extension_is_not_constructed": True,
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
    for n in range(4, 9):
        expected_rows = overflow_records(n, True)
        expected = {row["path_word"]: row for row in expected_rows}
        cell_map = {path_cells(word): word for word in expected}
        found = set()
        for word in all_dyck_words(n):
            validate_word(n, word)
            if area(word) == 4 and path_cells(word) in cell_map:
                found.add(word)
                require(cell_map[path_cells(word)] == word, (n, word))
        require(found == set(expected), (n, len(found), len(expected), found ^ set(expected)))
        for word, row in expected.items():
            require(path_cells(word) == pair_cells(row["pair_i"], row["pair_j"]), (n, row))
            partition = cross_pair_target(n, row["pair_i"], row["pair_j"])
            require(root_filter_partition(n, word) == partition and
                    path_from_partition(n, partition) == word, (n, word))
        checked += len(found)
    require(checked == 32, checked)
    return {"path_orders": [4, 8], "actual_overflow_paths_checked": 32,
            "all_type_B_Dyck_words_enumerated": True,
            "closed_form_words_recovered_by_exhaustive_area4_search": True}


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
            "finite_completions_through_order8": 1,
            "finite_audit_paths_per_completion": 32,
            "order8_paths_added": 13,
            "age1_order8_frozen_second_differences": [1, 0],
            "successive_unit_defects": [1, -1],
            "exhaustive_actual_path_crosscheck": exhaustive_path_crosscheck(),
            "project_module_imported": False, "target_file_read": False,
            "saved_target_provenance_independently_recomputed": False,
            "solver_used": False, "writes_files": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        }
        print(json.dumps(output, ensure_ascii=False, indent=2, sort_keys=True))
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc


if __name__ == "__main__":
    main()
