#!/usr/bin/env python3
"""Independent standard-library replay for round 136; read-only and target-free."""
from __future__ import annotations

import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区对角尾输运.json"
OLD = {0: (2,) * 6, 1: (3,) * 5, 2: (5, 6, 5, 2), 3: (7, 7)}
RESIDUAL = Counter({2: 9, 3: 6, 5: 3, 6: 1, 7: 3})
PREVIOUS3 = {"A": (0, 0), "B": (0, 1), "D": (0, 1)}


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def anchor(age):
    require(type(age) is int and age >= 0, age)
    return max(2, age)


# Independent closed-word, area-cell and partition implementation.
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



# Independent frozen-curvature candidates and reversal.
def seconds(values):
    return [values[x + 1] - 2 * values[x] + values[x - 1]
            for x in range(1, len(values) - 1)]


def multi(layers):
    return tuple(sorted(Counter(layers).items()))


def candidate(old, layers):
    old = tuple(old)
    layers = tuple(layers)
    require(len(layers) == len(old) + 1, (old, layers))
    beta = layers[0] - old[0]
    rho = None if len(old) == 1 else beta - (layers[1] - old[1])
    if len(old) >= 2:
        prefix = tuple(old[x] + beta - x * rho for x in range(len(old)))
        require(layers[:-1] == prefix and seconds(layers)[:-1] == seconds(old),
                (old, layers, beta, rho))
    return {"layers": layers, "beta": beta, "rho": rho, "tail": layers[-1],
            "new_curvature": seconds(layers)[-1] if len(old) >= 2 else None,
            "newborn": False}


def shear(old, beta, rho, tail):
    if len(old) == 1:
        require(rho is None, rho)
        layers = (old[0] + beta, tail)
    else:
        layers = tuple(old[x] + beta - x * rho for x in range(len(old))) + (tail,)
    return candidate(old, layers)


def baby(layer):
    return {"layers": (layer,), "beta": None, "rho": None, "tail": layer,
            "new_curvature": None, "newborn": True}


def rich_key(old, value):
    layers = value["layers"]
    require(candidate(old, layers)["beta"] == value["beta"], "candidate validation")
    return multi(layers), tuple(seconds(layers))


def oriented_key(old, value):
    layers = value["layers"]
    rebuilt = candidate(old, layers)
    require(all(rebuilt[key] == value[key]
                for key in ("beta", "rho", "tail", "new_curvature")), value)
    return value["new_curvature"], sum(layers), layers[-1]


def reverse(old, value):
    layers = value["layers"]
    curvature = seconds(layers)
    require(curvature == curvature[::-1], (old, layers, curvature))
    other = candidate(old, tuple(reversed(layers)))
    require(rich_key(old, other) == rich_key(old, value), "reversal data")
    if layers[0] == layers[-1]:
        require(other["layers"] == layers, ("fixed point", layers))
    else:
        require(other["layers"] != layers and other["tail"] != value["tail"],
                "nontrivial reversal")
    return other


def recover(old, new_curvature, layer_sum, tail):
    old = tuple(old)
    m = len(old)
    if m == 1:
        require(new_curvature is None, new_curvature)
        curvature = []
    else:
        curvature = seconds(old) + [new_curvature]
    particular = [0] * (m + 1)
    particular[m] = tail
    particular[m - 1] = 0
    for x in range(m - 2, -1, -1):
        particular[x] = curvature[x] - particular[x + 2] + 2 * particular[x + 1]
    denominator = m * (m + 1) // 2
    numerator = sum(particular) - layer_sum
    require(numerator % denominator == 0, (old, new_curvature, layer_sum, tail))
    slope = numerator // denominator
    layers = tuple(particular[x] + slope * (x - m) for x in range(m + 1))
    require(seconds(layers) == curvature and sum(layers) == layer_sum and
            layers[-1] == tail, (old, layers))
    return candidate(old, layers)



# Independent age/cohort coordinates and the two orbit maps.
def birth_order(age):
    return age + anchor(age) + 2


def active_ages(n):
    require(type(n) is int and n >= 4, n)
    return tuple(age for age in range(n + 1) if birth_order(age) <= n)


def newborn_age(n):
    rows = [age for age in active_ages(n) if birth_order(age) == n]
    require(len(rows) <= 1, (n, rows))
    return rows[0] if rows else None


def cohort_length(n, age):
    require(type(n) is int and n >= 4 and type(age) is int and age >= 0, (n, age))
    return max(0, n - birth_order(age) + 1)


def cohort_coordinates(n, age):
    length = cohort_length(n, age)
    r, j = anchor(age), n - age - 1
    return [(r + x, j) for x in range(length)]


def translation(motion, n, i, j):
    require(motion in ("i", "gap") and type(n) is int and n >= 4, (motion, n))
    age = n - j - 1
    require(2 <= i < j <= n - 1 and 0 <= age <= i and i >= anchor(age),
            (motion, n, i, j, age))
    end = (n + 1, i, j + 1) if motion == "i" else (n + 1, i + 1, j + 1)
    en, ei, ej = end
    require(en - ej - 1 == age and ei >= anchor(age) and 0 <= age <= ei,
            (motion, n, i, j, end))
    return list(end)


def transition_coordinates(n, age):
    require(type(n) is int and n >= 4 and age in active_ages(n), (n, age))
    m = cohort_length(n, age)
    require(m >= 1 and cohort_length(n + 1, age) == m + 1, (n, age, m))
    r, old_j = anchor(age), n - age - 1
    new_j = old_j + 1
    old = cohort_coordinates(n, age)
    new = cohort_coordinates(n + 1, age)
    require(old == [(r + x, old_j) for x in range(m)] and
            new == [(r + x, new_j) for x in range(m + 1)], (n, age, old, new))
    prefix_edges = []
    for x in range(m):
        require(translation("i", n, r + x, old_j) == [n + 1, r + x, new_j],
                (n, age, x))
        prefix_edges.append(((n, r + x, old_j), (n + 1, r + x, new_j)))
    require(translation("gap", n, r + m - 1, old_j) == [n + 1, r + m, new_j],
            (n, age, "tail"))
    tail_edge = ((n, r + m - 1, old_j), (n + 1, r + m, new_j))
    return {"n": n, "next_n": n + 1, "age": age, "old_length": m,
            "old_coordinates": old, "new_coordinates": new,
            "prefix_edges": prefix_edges, "tail_edge": tail_edge,
            "old_tail": [n, r + m - 1, old_j],
            "new_penultimate_by_T_i": [n + 1, r + m - 1, new_j],
            "new_tail_by_T_g": [n + 1, r + m, new_j]}


def newborn_coordinate(n):
    age = newborn_age(n)
    if age is None:
        return None
    r = anchor(age)
    require(cohort_coordinates(n, age) == [(r, r + 1)], (n, age))
    return n, r, r + 1


def formula_certificate():
    transitions = prefix_edges = tail_edges = births = covered = 0
    for n in range(4, 60):
        destinations = []
        for age in active_ages(n):
            row = transition_coordinates(n, age)
            destinations.extend(end for _, end in row["prefix_edges"])
            destinations.append(row["tail_edge"][1])
            transitions += 1
            prefix_edges += row["old_length"]
            tail_edges += 1
        baby = newborn_coordinate(n + 1)
        if baby is not None:
            destinations.append(baby)
            births += 1
        expected = [(n + 1, i, j) for age in active_ages(n + 1)
                    for i, j in cohort_coordinates(n + 1, age)]
        require(len(destinations) == len(set(destinations)) and
                set(destinations) == set(expected) and
                len(destinations) == len(expected), (n, "destination partition"))
        covered += len(destinations)
    require((transitions, prefix_edges, tail_edges, births, covered) ==
            (867, 17374, 867, 29, 18270), "formula totals")
    return {"source_transition_orders": [4, 59], "position_orders": [4, 60],
            "old_cohort_transitions": transitions,
            "old_prefix_T_i_edges": prefix_edges, "old_tail_T_g_edges": tail_edges,
            "newborn_diagonal_singletons": births,
            "noninitial_positions_covered_exactly_once": covered,
            "every_destination_partition_checked": True, "saved_target_read": False}


def direct_certificate():
    paths = {}
    for n in range(4, 13):
        for age in active_ages(n):
            for i, j in cohort_coordinates(n, age):
                key = (n, i, j)
                require(key not in paths, key)
                word = shallow_pair_word(i, j, age)
                partition = cross_pair_target(n, i, j)
                validate_word(n, word)
                require(area(word) == 4 and path_cells(word) == pair_cells(i, j) and
                        path_from_partition(n, partition) == word and
                        root_filter_partition(n, word) == partition, (key, word))
                paths[key] = word
    require(len(paths) == 131, len(paths))
    prefix_edges = tail_edges = births = covered = 0
    for n in range(4, 12):
        destinations = []
        for age in active_ages(n):
            row = transition_coordinates(n, age)
            for start, end in row["prefix_edges"]:
                require(start in paths and end in paths, (start, end))
                destinations.append(end)
                prefix_edges += 1
            start, end = row["tail_edge"]
            require(start in paths and end in paths, (start, end))
            destinations.append(end)
            tail_edges += 1
        baby = newborn_coordinate(n + 1)
        if baby is not None:
            require(baby in paths, baby)
            destinations.append(baby)
            births += 1
        require(len(destinations) == len(set(destinations)), (n, "direct overlap"))
        covered += len(destinations)
    require((prefix_edges, tail_edges, births, covered) == (98, 27, 5, 130),
            "direct totals")
    start, end = (4, 2, 3), (5, 3, 4)
    require(not paths[end].startswith(paths[start]), "T_g suffix counterexample")
    return {"orders": [4, 12], "actual_paths_checked": len(paths),
            "path_word_area_cells_and_partition_inverse_checked": True,
            "old_prefix_T_i_edges": prefix_edges, "old_tail_T_g_edges": tail_edges,
            "newborn_diagonal_singletons": births,
            "noninitial_positions_covered_exactly_once": covered,
            "T_g_non_suffix_example": {
                "start_n_i_j": list(start), "end_n_i_j": list(end),
                "start_word": paths[start], "end_word": paths[end],
                "end_is_start_plus_fixed_suffix": False},
            "saved_target_read": False}


# Diagonal orbit certificates and explicit recovery.
def diagonal_key(old, value):
    rebuilt = candidate(old, value["layers"])
    require(all(rebuilt[key] == value[key]
                for key in ("beta", "rho", "tail", "new_curvature")), value)
    layers = value["layers"]
    return value["new_curvature"], sum(layers), layers[-1] - old[-1]


def reversed_diagonal_keys(old, value):
    layers = value["layers"]
    other = reverse(old, value)
    first, second = diagonal_key(old, value), diagonal_key(old, other)
    require(second[2] - first[2] == layers[0] - layers[-1], (first, second))
    require((first == second) == (layers == other["layers"]), (first, second))
    return {"original": first, "reversed": second,
            "increment_difference": second[2] - first[2],
            "keys_differ_exactly_when_reversal_is_nontrivial": True}


def recover_diagonal(old, new_curvature, layer_sum, increment):
    require(type(increment) is int, increment)
    return recover(old, new_curvature, layer_sum, old[-1] + increment)


def algebra_certificate():
    recoveries = reversals = 0
    rows = {}
    for m in range(1, 6):
        local_recoveries = local_reversals = 0
        for old in itertools.product((-1, 0, 1), repeat=m):
            if m == 1:
                parameters = ((b, None, t) for b in range(-2, 3) for t in range(-2, 3))
            else:
                parameters = ((b, r, t) for b in range(-2, 3)
                              for r in range(-2, 3) for t in range(-2, 3))
            for beta, rho, tail in parameters:
                value = shear(old, beta, rho, tail)
                key = diagonal_key(old, value)
                rebuilt = recover_diagonal(old, *key)
                require(rebuilt == value and diagonal_key(old, rebuilt) == key,
                        (old, value, rebuilt))
                recoveries += 1
                local_recoveries += 1
                layers = value["layers"]
                curvature = seconds(layers)
                if curvature == curvature[::-1] and layers[0] != layers[-1]:
                    reversed_diagonal_keys(old, value)
                    reversals += 1
                    local_reversals += 1
        rows[str(m)] = {"recoveries": local_recoveries,
                        "nontrivial_reversals_distinguished": local_reversals}
    require((recoveries, reversals) == (45075, 1412), "algebra totals")
    return {"scope": "old lengths 1..5; old values in {-1,0,1}; beta,rho,tail in [-2,2]",
            "bounds_belong_only_to_this_finite_cross_check": True,
            "diagonal_oriented_recoveries": recoveries,
            "nontrivial_reversals_distinguished": reversals,
            "by_old_length": rows, "saved_target_read": False}

# Independent exhaustive residual fiber and explicit diagonal H values.
def options(old, residual):
    support = sorted(residual)
    if len(old) == 1:
        triples = ((p, None, t) for p in support for t in support)
    else:
        triples = ((p, q, t) for p in support for q in support for t in support)
    result = []
    for p, q, t in triples:
        beta = p - old[0]
        rho = None if len(old) == 1 else beta - (q - old[1])
        value = shear(old, beta, rho, t)
        counts = Counter(value["layers"])
        if all(counts[layer] <= residual[layer] for layer in counts):
            result.append(value)
    return result


def solve(options_by_age, residual):
    ages = sorted(options_by_age)
    solutions = []

    def visit(index, remaining, chosen):
        if index == len(ages):
            if not remaining:
                solutions.append(tuple(chosen))
            return
        for value in options_by_age[ages[index]]:
            counts = Counter(value["layers"])
            if all(counts[layer] <= remaining[layer] for layer in counts):
                following = remaining.copy()
                following.subtract(counts)
                for layer in list(following):
                    if not following[layer]:
                        del following[layer]
                visit(index + 1, following, chosen + [value])

    visit(0, residual.copy(), [])
    return solutions


def solution_rich(solution):
    return tuple([rich_key(OLD[age], solution[age]) for age in range(4)] +
                 [(multi(solution[4]["layers"]), ())])


def solution_diagonal(solution):
    return tuple([diagonal_key(OLD[age], solution[age]) for age in range(4)] +
                 [(solution[4]["layers"][0],)])


def solution_key(solution):
    return tuple(value["layers"] for value in solution)


def layers_from_table(age, z, table):
    r = anchor(age)
    return [2 * r + 1 + x + z - table["A"][x] - table["B"][z] - x * table["D"][z]
            for x in range(z + 1)]


def extend_table(age, table, beta, rho, tail):
    m = len(table["A"])
    old = layers_from_table(age, m - 1, table)
    extension = shear(old, beta, rho, tail)
    A, B, D = (list(table[name]) for name in ("A", "B", "D"))
    B.append(B[-1] + 1 - beta)
    if m == 1:
        A.append(A[0])
        D.append(1 - (extension["layers"][1] - extension["layers"][0]))
    else:
        D.append(D[-1] + rho)
        A.append(2 * A[-1] - A[-2] - extension["new_curvature"])
    result = {"A": tuple(A), "B": tuple(B), "D": tuple(D)}
    require(layers_from_table(age, m, result) == list(extension["layers"]), result)
    for z in range(m):
        require(layers_from_table(age, z, result) == layers_from_table(age, z, table),
                (age, z, "prefix"))
    return result


def table_H(table, x, z):
    require(0 <= x <= z < len(table["A"]), (x, z, table))
    return table["A"][x] + table["B"][z] + x * table["D"][z]


def synthetic_certificate():
    option_rows = {age: options(OLD[age], RESIDUAL) for age in range(4)}
    option_rows[4] = [baby(layer) for layer in sorted(RESIDUAL)]
    require({age: len(option_rows[age]) for age in range(5)} ==
            {0: 9, 1: 10, 2: 18, 3: 112, 4: 5}, "options")
    solutions = solve(option_rows, RESIDUAL)
    require(len(solutions) == 2170, len(solutions))
    groups = defaultdict(list)
    diagonal_keys = set()
    for solution in solutions:
        groups[solution_rich(solution)].append(solution)
        diagonal_keys.add(solution_diagonal(solution))
    histogram = Counter(map(len, groups.values()))
    require(histogram == {1: 420, 2: 875} and len(groups) == 1295 and
            len(diagonal_keys) == 2170, "synthetic totals")
    separated = 0
    for group in groups.values():
        if len(group) == 1:
            continue
        first, second = group
        different = [age for age in range(5)
                     if first[age]["layers"] != second[age]["layers"]]
        require(different == [3] and
                diagonal_key(OLD[3], first[3]) != diagonal_key(OLD[3], second[3]),
                "doubleton")
        separated += 1
    require(separated == 875, separated)
    expected_left = ((2,) * 7, (3, 3, 3, 3, 3, 2), (2, 5, 6, 5, 3),
                     (5, 7, 7), (7,))
    expected_right = expected_left[:3] + ((7, 7, 5), (7,))
    keys = {solution_key(solution): solution for solution in solutions}
    left, right = keys[expected_left], keys[expected_right]
    coordinates = transition_coordinates(9, 3)
    require(coordinates["old_tail"] == [9, 4, 5] and
            coordinates["new_tail_by_T_g"] == [10, 5, 6], coordinates)
    start_word, end_word = shallow_pair_word(4, 5, 3), shallow_pair_word(5, 6, 3)
    validate_word(9, start_word)
    validate_word(10, end_word)
    sides = []
    for name, solution in (("left", left), ("right", right)):
        value = solution[3]
        table = extend_table(3, PREVIOUS3, value["beta"], value["rho"], value["tail"])
        old_H, new_H = table_H(table, 1, 1), table_H(table, 2, 2)
        increment = value["layers"][-1] - OLD[3][-1]
        require(increment == 2 - (new_H - old_H), (name, table, increment))
        key = diagonal_key(OLD[3], value)
        require(recover_diagonal(OLD[3], *key)["layers"] == value["layers"], key)
        sides.append({"side": name, "layers": list(value["layers"]),
                      "beta": value["beta"], "rho": value["rho"],
                      "tail": value["tail"], "new_curvature": value["new_curvature"],
                      "layer_sum": sum(value["layers"]), "diagonal_increment": increment,
                      "diagonal_H_old": old_H, "diagonal_H_new": new_H,
                      "diagonal_H_increment": new_H - old_H,
                      "diagonal_oriented_key": list(key)})
    require([row["diagonal_increment"] for row in sides] == [0, -2], sides)
    return {"old_order": 9, "new_order": 10, "exact_completions": len(solutions),
            "curvature_multiset_equivalence_classes": len(groups),
            "curvature_multiset_class_size_histogram": {str(key): histogram[key]
                                                         for key in sorted(histogram)},
            "reversal_doubletons_separated_by_diagonal_increment": separated,
            "unique_diagonal_oriented_solution_keys": len(diagonal_keys),
            "explicit_age3_reversal_pair": {
                "old_layers": list(OLD[3]), "old_tail_n_i_j": coordinates["old_tail"],
                "new_penultimate_n_i_j_by_T_i": coordinates["new_penultimate_by_T_i"],
                "new_tail_n_i_j_by_T_g": coordinates["new_tail_by_T_g"],
                "old_tail_path_word": start_word, "new_tail_path_word": end_word,
                "sides": sides, "same_unoriented_curvature_and_multiset": True,
                "same_layer_sum_and_new_curvature": True,
                "only_diagonal_increment_changes_in_the_oriented_key": True},
            "saved_target_read": False}


def build_analysis():
    formula = formula_certificate()
    direct = direct_certificate()
    algebra = algebra_certificate()
    synthetic = synthetic_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-diagonal-tail-transport-round136-v1",
            "round": 136, "date": "2026-12-04", "target_file_read": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorems": False,
            "finite_cross_check_bounds_are_not_theorem_bounds": True,
            "arbitrary_order_coordinate_partition_proved": True,
            "arbitrary_order_diagonal_oriented_recovery_proved": True,
            "actual_path_coordinate_source_of_tail_constructed": True,
            "independent_natural_numerical_rule_for_H_or_tail_constructed": False,
            "saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False},
        "arbitrary_order_theorem": {
            "old_prefix_map": "(x,z-1)->(x,z) by T_i for 0<=x<z",
            "new_tail_map": "(z-1,z-1)->(z,z) by T_g",
            "new_positions_partition": "T_i(old cohort) disjoint union T_g(old tail) disjoint union optional newborn singleton",
            "diagonal_H": "eta_z=H(z,z)=A(z)+B(z)+zD(z)",
            "diagonal_tail_layer": "tau_z=k_z(z)=2r+2z+1-eta_z",
            "diagonal_increment": "g_z=tau_z-tau_(z-1)=2-(eta_z-eta_(z-1))",
            "expanded_increment": "g_z=2-(A(z)-A(z-1))-(B(z)-B(z-1))-(zD(z)-(z-1)D(z-1))",
            "oriented_certificate": "(new_curvature,sum(L),g=L_m-K_(m-1))",
            "recovery": "tail=K_(m-1)+g, then theorem 141.2",
            "reversal_increment_difference": "g(reverse(L))-g(L)=l_0-l_m",
            "all_nontrivial_palindromic_reversals_distinguished": True,
            "T_g_is_a_coordinate_map_not_a_fixed_word_suffix_operation": True,
            "natural_numerical_H_rule_not_constructed": True},
        "formula_path_certificate": formula,
        "direct_path_certificate": direct,
        "finite_algebra_cross_check": algebra,
        "target_free_order10_example": synthetic,
        "summary": {
            "formula_old_prefix_T_i_edges": formula["old_prefix_T_i_edges"],
            "formula_old_tail_T_g_edges": formula["old_tail_T_g_edges"],
            "formula_noninitial_positions_covered": formula["noninitial_positions_covered_exactly_once"],
            "direct_actual_paths_checked": direct["actual_paths_checked"],
            "diagonal_oriented_recoveries_checked": algebra["diagonal_oriented_recoveries"],
            "finite_nontrivial_reversals_distinguished": algebra["nontrivial_reversals_distinguished"],
            "synthetic_exact_completions": synthetic["exact_completions"],
            "synthetic_unique_diagonal_keys": synthetic["unique_diagonal_oriented_solution_keys"],
            "saved_target_read": False, "original_problem_solved": False},
        "evidence_boundary": {
            "arbitrary_order_results": ["actual coordinate partition by T_i,T_g and birth",
                                        "diagonal boundary formula and transport increment",
                                        "unique recovery and reversal separation"],
            "finite_results_only": [17374, 867, 29, 18270, 131, 45075, 1412, 2170, 1295, 875],
            "coordinate_source_is_not_an_independent_natural_value_rule": True,
            "per_age_layer_sum_still_has_no_independent_natural_selection_rule": True,
            "no_order10_saved_target_residual_used_or_constructed": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True}}


def verify(path=WITNESS):
    path = Path(path)
    raw_bytes = path.read_bytes()
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field-level reconstruction mismatch")
    encoded = (json.dumps(rebuilt, ensure_ascii=False, sort_keys=True,
                          separators=(",", ":")) + "\n").encode("utf-8")
    require(raw_bytes == encoded, "byte-level reconstruction mismatch")
    return {"bytes": len(encoded), "sha256": hashlib.sha256(encoded).hexdigest(),
            **rebuilt["summary"]}


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))
