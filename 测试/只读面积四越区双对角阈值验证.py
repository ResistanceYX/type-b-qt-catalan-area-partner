#!/usr/bin/env python3
"""Standard-library independent replay of both round-140 witnesses.

No project module or saved-target file is read. Saved residuals and their
source string are explicit audit inputs; their provenance is not recomputed.
The bounded stable-extension search corroborates, but does not prove, the
general arbitrary-integer double-threshold obstruction.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path
from typing import Callable

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区双对角阈值族.json"
DEFAULT_AUDIT = ROOT / "见证" / "行运动" / "面积四越区双对角阈值残差有限审计.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_AGE = 10
MAX_Z = 12
MIN_THRESHOLD = -3
MAX_THRESHOLD = 8
AUDIT_REPLAY_MAX_ORDER = 9
AUDIT_MIN_THRESHOLD = -4
AUDIT_MAX_THRESHOLD = 6


class ReplayError(ValueError):
    """An independent double-threshold or witness replay check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def birth_order(age: int) -> int:
    return age + anchor(age) + 2


def active_ages(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 4, n)
    return tuple(age for age in range(n + 1) if birth_order(age) <= n)


def newborn_age(n: int) -> int | None:
    require(type(n) is int and n >= 4, n)
    return next((age for age in active_ages(n) if birth_order(age) == n), None)


def cohort_length(n: int, age: int) -> int:
    require(type(n) is int and n >= 4 and type(age) is int and age >= 0, (n, age))
    return max(0, n - birth_order(age) + 1)


def base_layer_sum(age: int, z: int) -> int:
    require(type(z) is int and z >= 0, z)
    return (z + 1) * (4 * anchor(age) + 2 + 3 * z) // 2


def validate_xz(x: int, z: int) -> None:
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))


def one_sided_deviation(z: int, threshold_f: int) -> int:
    require(type(z) is int and z >= 0 and type(threshold_f) is int, (z, threshold_f))
    if threshold_f < 0:
        return (z + 1) * (z - 2 * threshold_f) // 2
    if threshold_f <= z:
        return (z - threshold_f + 1) * (z - threshold_f) // 2
    return 0


def validate_threshold_pair(threshold_f: int, threshold_h: int) -> None:
    require(type(threshold_f) is int and type(threshold_h) is int,
            (threshold_f, threshold_h))


def double_H(x: int, z: int, threshold_f: int, threshold_h: int) -> int:
    require(type(x) is int and type(z) is int and x >= 0 and z >= 0, (x, z))
    validate_threshold_pair(threshold_f, threshold_h)
    return max(0, x - threshold_f) + max(0, z - threshold_h)


def double_layer(age: int, x: int, z: int,
                 threshold_f: int, threshold_h: int) -> int:
    require(type(age) is int and age >= 0, age)
    validate_xz(x, z)
    validate_threshold_pair(threshold_f, threshold_h)
    return 2 * anchor(age) + 1 + x + z - double_H(x, z, threshold_f, threshold_h)


def closed_form_deviation(z: int, threshold_f: int, threshold_h: int) -> int:
    require(type(z) is int and z >= 0, z)
    validate_threshold_pair(threshold_f, threshold_h)
    return (one_sided_deviation(z, threshold_f) +
            (z + 1) * max(0, z - threshold_h))


@lru_cache(maxsize=None)
def double_row(age: int, z: int, threshold_f: int, threshold_h: int) -> dict:
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0, (age, z))
    validate_threshold_pair(threshold_f, threshold_h)
    r = anchor(age)
    corrections_x = [max(0, x - threshold_f) for x in range(z + 1)]
    correction_z = max(0, z - threshold_h)
    corrections = [value + correction_z for value in corrections_x]
    layers = [2 * r + 1 + x + z - corrections[x] for x in range(z + 1)]
    require(layers == [2 * r + 1 + min(x, threshold_f) + min(z, threshold_h)
                       for x in range(z + 1)],
            (age, z, threshold_f, threshold_h, layers))
    eta = max(0, z - threshold_f) + correction_z
    tau = 2 * r + 1 + min(z, threshold_f) + min(z, threshold_h)
    require(tau == 2 * r + 2 * z + 1 - eta == layers[-1],
            (age, z, threshold_f, threshold_h))
    deviation = sum(corrections)
    require(deviation == closed_form_deviation(z, threshold_f, threshold_h),
            (z, threshold_f, threshold_h, deviation))
    curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                 for x in range(1, z)]
    expected_curvature = [-1 if 1 <= threshold_f < z and x == threshold_f else 0
                          for x in range(1, z)]
    require(curvature == expected_curvature,
            (age, z, threshold_f, threshold_h, curvature))
    plateau = max(1, min(z + 1, z - threshold_f + 1))
    require(layers.count(layers[-1]) == plateau,
            (age, z, threshold_f, threshold_h, layers, plateau))
    result = {
        "H": corrections, "H_x": corrections_x, "H_z": correction_z,
        "layers": layers, "eta": eta, "tau": tau,
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation, "curvature": curvature,
        "plateau_multiplicity": plateau,
    }
    require(result["layer_sum"] == result["base_layer_sum"] - deviation, result)
    if z:
        previous = double_row(age, z - 1, threshold_f, threshold_h)
        prefix = int(1 <= z <= threshold_h)
        result["prefix_increment"] = prefix
        result["g"] = tau - previous["tau"]
        require(result["g"] == int(1 <= z <= threshold_f) + int(1 <= z <= threshold_h),
                (age, z, threshold_f, threshold_h, result["g"]))
        require(layers[:-1] == [value + prefix for value in previous["layers"]],
                (age, z, threshold_f, threshold_h, "T_i prefix"))
    return result


@lru_cache(maxsize=None)
def one_sided_reference_row(age: int, z: int, threshold_f: int) -> dict:
    """Independent round-139 formula, used only as a rowwise cross-check."""
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0 and
            type(threshold_f) is int, (age, z, threshold_f))
    r = anchor(age)
    corrections = [max(0, x - threshold_f) for x in range(z + 1)]
    layers = [2 * r + 1 + x + z - corrections[x] for x in range(z + 1)]
    require(layers == [2 * r + 1 + z + min(x, threshold_f)
                       for x in range(z + 1)], (age, z, threshold_f))
    eta = max(0, z - threshold_f)
    tau = 2 * r + 1 + z + min(z, threshold_f)
    deviation = sum(corrections)
    require(deviation == one_sided_deviation(z, threshold_f), (z, threshold_f))
    curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                 for x in range(1, z)]
    require(curvature == [-1 if 1 <= threshold_f < z and x == threshold_f else 0
                          for x in range(1, z)], (age, z, threshold_f))
    plateau = max(1, min(z + 1, z - threshold_f + 1))
    result = {
        "H": corrections, "layers": layers, "eta": eta, "tau": tau,
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation, "curvature": curvature,
        "plateau_multiplicity": plateau,
    }
    require(tau == layers[-1] and result["layer_sum"] ==
            result["base_layer_sum"] - deviation, result)
    if z:
        previous = one_sided_reference_row(age, z - 1, threshold_f)
        result["g"] = tau - previous["tau"]
        require(result["g"] == (2 if 1 <= z <= threshold_f else 1) and
                layers[:-1] == [value + 1 for value in previous["layers"]],
                (age, z, threshold_f))
    return result


def one_sided_row(age: int, z: int, threshold_f: int) -> dict:
    """On any fixed row, h=z+1 exactly suppresses the second hinge."""
    row = double_row(age, z, threshold_f, z + 1)
    previous = one_sided_reference_row(age, z, threshold_f)
    for key in ("H", "layers", "eta", "tau", "layer_sum", "base_layer_sum",
                "sum_deviation", "curvature", "plateau_multiplicity"):
        require(row[key] == previous[key], (age, z, threshold_f, key))
    if z:
        require(row["g"] == previous["g"] and row["prefix_increment"] == 1,
                (age, z, threshold_f))
    return row


def uniform_reference_row(age: int, z: int) -> dict:
    """Independent direct evaluation of the round-138 uniform rule."""
    r = anchor(age)
    corrections = [max(0, x - age) for x in range(z + 1)]
    layers = [2 * r + 1 + x + z - corrections[x] for x in range(z + 1)]
    deviation = (z - age) * (z - age + 1) // 2 if z > age else 0
    return {
        "H": corrections, "layers": layers,
        "eta": max(0, z - age), "tau": 2 * r + 1 + z + min(z, age),
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation,
        "curvature": [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                      for x in range(1, z)],
        "plateau_multiplicity": max(1, z - age + 1),
    }


def uniform_row(age: int, z: int) -> dict:
    """The round-138 uniform rule is recovered rowwise by f=a,h=z+1."""
    row = one_sided_row(age, z, age)
    previous = uniform_reference_row(age, z)
    for key in ("H", "layers", "eta", "tau", "layer_sum", "base_layer_sum",
                "sum_deviation", "curvature", "plateau_multiplicity"):
        require(row[key] == previous[key], (age, z, key))
    return row


def birth_layer(age: int, threshold_f: int, threshold_h: int) -> int:
    require(type(age) is int and age >= 0, age)
    validate_threshold_pair(threshold_f, threshold_h)
    value = double_row(age, 0, threshold_f, threshold_h)["layers"][0]
    require(value == 2 * anchor(age) + 1 + min(0, threshold_f) + min(0, threshold_h)
            and value <= 2 * anchor(age) + 1,
            (age, threshold_f, threshold_h, value))
    return value


def negative_two_age0_row(n: int, threshold_h: int) -> list[int]:
    """Age-zero row for f(0)=-2 and integer h(0)>=1."""
    require(type(n) is int and n >= 4 and type(threshold_h) is int and threshold_h >= 1,
            (n, threshold_h))
    z = n - 4
    layers = double_row(0, z, -2, threshold_h)["layers"]
    require(layers == [3 + min(z, threshold_h)] * (n - 3), (n, threshold_h, layers))
    return layers


def predicted_layers(n: int, thresholds: dict[int, tuple[int, int]]) -> dict[int, list[int]]:
    require(type(n) is int and n >= 4 and type(thresholds) is dict and
            set(thresholds) == set(active_ages(n)), (n, thresholds))
    result = {}
    for age in active_ages(n):
        pair = thresholds[age]
        require(type(pair) is tuple and len(pair) == 2, (age, pair))
        validate_threshold_pair(*pair)
        z = cohort_length(n, age) - 1
        result[age] = double_row(age, z, *pair)["layers"]
    return result


def combined_counter(rows: dict[int, list[int]]) -> Counter[int]:
    return Counter(itertools.chain.from_iterable(rows.values()))


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def threshold_tables() -> tuple[tuple[str, Callable[[int, int], tuple[int, int]]], ...]:
    return (
        ("round138_uniform_rowwise", lambda age, z: (age, z + 1)),
        ("constant_negative_two_zero", lambda age, z: (-2, 0)),
        ("constant_negative_two_two", lambda age, z: (-2, 2)),
        ("constant_zero_zero", lambda age, z: (0, 0)),
    )


def overflow_coordinates(n: int) -> list[tuple[int, int, int, int, int]]:
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            age = n - j - 1
            if not 0 <= age <= i:
                continue
            r = anchor(age)
            x, z = i - r, j - r - 1
            require(0 <= x <= z and n == birth_order(age) + z and
                    z == cohort_length(n, age) - 1, (n, i, j, age, x, z))
            records.append((i, j, age, x, z))
    require(len(records) == sum(cohort_length(n, age) for age in active_ages(n)),
            (n, len(records)))
    return records


def birth_prefix(i: int) -> str:
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def birth_word(i: int, j: int) -> str:
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    birth = birth_word(i, j)
    return birth if age == 0 else birth + "EE" + "NE" * (age - 1)


def path_cells(word: str) -> set[tuple[int, int]]:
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
            x += 1
        require(0 <= x <= y <= 2 * n, (word, step, x, y))
    return cells


def root_poset_cells(n: int) -> set[tuple[int, int]]:
    return {(i, j) for i in range(2 * n) for j in range(2 * n)
            if i < j and i + j <= 2 * n - 1}


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    ideal = path_cells(word)
    triangular = root_poset_cells(n)
    require(ideal <= triangular, (n, word, "ideal outside root triangle"))
    transformed = {(i, 2 * n - 1 - j) for i, j in triangular - ideal}
    lengths = []
    a = 0
    while any(left == a for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == a)
        require(row == list(range(a, a + len(row))), (n, word, "noncontiguous row"))
        lengths.append(len(row))
        a += 1
    partition = tuple(lengths)
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    require(shifted == transformed and sum(partition) == n * n - len(ideal),
            (n, word, partition))
    return partition


def word_from_ideal(n: int, ideal: set[tuple[int, int]]) -> str:
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E run"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y, (n, "E step"))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, result))
    return result


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    root_filter = {(a, 2 * n - 1 - b) for a, b in shifted}
    triangular = root_poset_cells(n)
    require(root_filter <= triangular, (n, partition))
    word = word_from_ideal(n, triangular - root_filter)
    require(root_filter_partition(n, word) == partition, (n, partition, word))
    return word


def expected_pair_partition(n: int, i: int, j: int) -> tuple[int, ...]:
    order = n - 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    tail = tuple(part - loss for part, loss in zip(staircase, losses) if part - loss > 0)
    target = (2 * n - 2,) + tail
    require(all(target[k] > target[k + 1] for k in range(len(target) - 1)) and
            sum(target) == n * n - 4, (n, i, j, target))
    return target


def validate_direct_word(n: int, i: int, j: int, age: int) -> None:
    word = shallow_pair_word(i, j, age)
    require(len(word) == 2 * n and set(word) <= {"N", "E"}, (n, i, j, age, word))
    cells = path_cells(word)
    require(cells == {(0, 1), (1, 2), (i, i + 1), (j, j + 1)} and len(cells) == 4,
            (n, i, j, age, word, cells))
    partition = root_filter_partition(n, word)
    require(partition == expected_pair_partition(n, i, j) and
            path_from_partition(n, partition) == word, (n, i, j, age, partition))


def formula_path_certificate() -> dict:
    positions = evaluations = births = 0
    by_rule = Counter()
    for n in range(4, FORMULA_MAX_ORDER + 1):
        records = overflow_coordinates(n)
        require(len(records) == sum(cohort_length(n, age) for age in active_ages(n)),
                (n, len(records)))
        for i, j, age, x, z in records:
            require(n == birth_order(age) + z and
                    z == cohort_length(n, age) - 1, (n, i, j, age, x, z))
            for name, function in threshold_tables():
                threshold_f, threshold_h = function(age, z)
                observed = i + j - double_H(x, z, threshold_f, threshold_h)
                expected = double_row(age, z, threshold_f, threshold_h)["layers"][x]
                require(observed == expected == double_layer(age, x, z, threshold_f, threshold_h),
                        (n, i, j, age, threshold_f, threshold_h, observed, expected))
                if name == "round138_uniform_rowwise":
                    require(observed == uniform_row(age, z)["layers"][x] and
                            double_H(x, z, threshold_f, threshold_h) == max(0, x - age),
                            (n, i, j, age))
                by_rule[name] += 1
                evaluations += 1
            births += z == 0
            positions += 1
    require(positions == 18271 and evaluations == 4 * positions,
            (positions, evaluations))
    return {
        "orders": [4, FORMULA_MAX_ORDER], "overflow_positions": positions,
        "cohort_birth_positions": births, "layer_evaluations": evaluations,
        "evaluations_by_rule": dict(sorted(by_rule.items())),
        "all_four_rules_checked_on_every_formula_position": True,
        "round138_rule_recovered_rowwise": True, "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    positions = evaluations = 0
    for n in range(4, DIRECT_MAX_ORDER + 1):
        for i, j, age, x, z in overflow_coordinates(n):
            validate_direct_word(n, i, j, age)
            for name, function in threshold_tables():
                threshold_f, threshold_h = function(age, z)
                observed = i + j - double_H(x, z, threshold_f, threshold_h)
                expected = double_row(age, z, threshold_f, threshold_h)["layers"][x]
                require(observed == expected, (n, i, j, age, name, observed, expected))
                evaluations += 1
            positions += 1
    require(positions == 131 and evaluations == 524, (positions, evaluations))
    return {
        "orders": [4, DIRECT_MAX_ORDER], "actual_overflow_paths": positions,
        "layer_evaluations": evaluations,
        "actual_path_area_cells_and_partition_inverse_checked_by_round121_engine": True,
        "saved_target_read": False,
    }


def cohort_certificate() -> dict:
    rows = positions = births = prefix_edges = curvature_entries = 0
    negative_curvature_rows = round139_rows = uniform_rows = forced_rows = 0
    prefix_frozen_rows = tail_zero_rows = tail_two_rows = 0
    examples = []
    wanted = {(0, 2, -2, 1), (0, 2, -2, 2), (2, 5, -2, 0),
              (2, 5, 0, 0), (2, 5, 2, 3), (2, 5, 4, 1), (2, 5, 8, 8)}
    for age in range(MAX_AGE + 1):
        for z in range(MAX_Z + 1):
            for threshold_f in range(MIN_THRESHOLD, MAX_THRESHOLD + 1):
                for threshold_h in range(MIN_THRESHOLD, MAX_THRESHOLD + 1):
                    row = double_row(age, z, threshold_f, threshold_h)
                    naive_layers = [2 * anchor(age) + 1 + x + z -
                                    double_H(x, z, threshold_f, threshold_h)
                                    for x in range(z + 1)]
                    require(row["layers"] == naive_layers,
                            (age, z, threshold_f, threshold_h))
                    require(row["sum_deviation"] == sum(row["H"]),
                            (age, z, threshold_f, threshold_h))
                    if z == 0:
                        births += 1
                        require(birth_layer(age, threshold_f, threshold_h) ==
                                row["layers"][0] <= 2 * anchor(age) + 1,
                                (age, threshold_f, threshold_h))
                    else:
                        prefix_frozen_rows += row["prefix_increment"] == 0
                        tail_zero_rows += row["g"] == 0
                        tail_two_rows += row["g"] == 2
                    if threshold_h == z + 1:
                        round139_rows += 1
                        previous = one_sided_reference_row(age, z, threshold_f)
                        for key in ("H", "layers", "eta", "tau", "layer_sum",
                                    "base_layer_sum", "sum_deviation", "curvature",
                                    "plateau_multiplicity"):
                            require(row[key] == previous[key],
                                    (age, z, threshold_f, threshold_h, key))
                    if threshold_f == age and threshold_h == z + 1:
                        uniform_rows += 1
                        require(uniform_row(age, z) == row, (age, z))
                    if age == 0 and threshold_f == -2 and threshold_h >= 1:
                        forced_rows += 1
                        require(row["layers"] == negative_two_age0_row(z + 4, threshold_h),
                                (z, threshold_h, row))
                    rows += 1
                    positions += z + 1
                    prefix_edges += z
                    curvature_entries += len(row["curvature"])
                    negative_curvature_rows += any(row["curvature"])
                    key = (age, z, threshold_f, threshold_h)
                    if key in wanted:
                        examples.append({"age": age, "z": z,
                                         "threshold_f": threshold_f, "threshold_h": threshold_h,
                                         **{name: row[name] for name in
                                            ("H", "H_x", "H_z", "layers", "eta", "tau", "g",
                                             "prefix_increment", "layer_sum", "sum_deviation",
                                             "curvature", "plateau_multiplicity") if name in row}})
    require(len(examples) == len(wanted), examples)
    return {
        "ages": [0, MAX_AGE], "z_values": [0, MAX_Z],
        "thresholds": [MIN_THRESHOLD, MAX_THRESHOLD],
        "threshold_pairs_per_age_and_z": (MAX_THRESHOLD - MIN_THRESHOLD + 1) ** 2,
        "rows_checked": rows, "positions_checked": positions,
        "birth_rows_checked": births, "prefix_T_i_edges_checked": prefix_edges,
        "prefix_frozen_rows_checked": prefix_frozen_rows,
        "zero_diagonal_tail_increment_rows_checked": tail_zero_rows,
        "two_diagonal_tail_increment_rows_checked": tail_two_rows,
        "curvature_entries_checked": curvature_entries,
        "rows_with_one_negative_curvature_checked": negative_curvature_rows,
        "round139_rows_identified": round139_rows,
        "round138_uniform_rows_identified": uniform_rows,
        "forced_negative_two_age0_rows_checked": forced_rows,
        "examples": examples, "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only target-free double-threshold certificates."""
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    cohorts = cohort_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-double-thresholds-round140-v1",
            "round": 140, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorem": False,
            "arbitrary_integer_double_threshold_cohorts_proved": True,
            "prefix_increment_can_be_zero": True,
            "diagonal_tail_increment_can_be_zero": True,
            "finite_saved_target_audit_in_main_witness": False,
            "uniform_rule_target_compatible_claimed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "domain": "x=i-r, z=j-r-1, 0<=x<=z, r=max(2,a), n=a+r+2+z",
            "threshold_tables": "f,h are arbitrary integer-valued functions of age a",
            "H": "H_(f,h)=max(0,x-f(a))+max(0,z-h(a))",
            "layers": "k_z(x)=2*r+1+min(x,f(a))+min(z,h(a))",
            "eta_tau": "eta_z=max(0,z-f)+max(0,z-h); tau_z=2*r+1+min(z,f)+min(z,h)",
            "prefix_transport": "T_i adds 1 exactly when 1<=z<=h, and adds 0 otherwise",
            "diagonal_transport": "g_z=1_{1<=z<=f}+1_{1<=z<=h}, hence g_z is 0,1 or 2",
            "sum": "S_z=S_z^0-D_z(f)-(z+1)*max(0,z-h)",
            "curvature": "the only possible nonzero horizontal second difference is c_f=-1 when 1<=f<z",
            "plateau_multiplicity": "max(1,min(z+1,z-f+1))",
            "birth_layer": "2*r+1+min(0,f)+min(0,h)<=2*r+1",
            "negative_two_age0": "if f(0)=-2 and h(0)>=1, the order-n age-0 row is [3+min(n-4,h(0))] repeated n-3 times",
            "round139_rowwise_special_case": "on any fixed row, h=z+1 suppresses the second hinge and recovers H_f=max(0,x-f)",
        },
        "formula_path_certificate": formula,
        "direct_path_certificate": direct,
        "cohort_certificate": cohorts,
        "summary": {
            "formula_overflow_positions": formula["overflow_positions"],
            "formula_layer_evaluations": formula["layer_evaluations"],
            "direct_actual_overflow_paths": direct["actual_overflow_paths"],
            "direct_layer_evaluations": direct["layer_evaluations"],
            "threshold_rows_checked": cohorts["rows_checked"],
            "threshold_positions_checked": cohorts["positions_checked"],
            "prefix_frozen_rows_checked": cohorts["prefix_frozen_rows_checked"],
            "zero_diagonal_tail_increment_rows_checked": cohorts["zero_diagonal_tail_increment_rows_checked"],
            "round139_rows_identified": cohorts["round139_rows_identified"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_result_is_only_the_double_threshold_family_formulas": True,
            "finite_windows_are_replay_not_theorem_bounds": True,
            "saved_residual_exclusion_is_not_in_main_witness": True,
            "no_independent_path_geometry_selects_a_threshold_table": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def saved_residuals() -> tuple[str, dict[int, Counter[int]]]:
    """Explicit audit input; no saved-target provenance is recomputed here."""
    source = ("adjacent committed source_data records: published/cyclic n<=4, "
              "reported direct-computation n=5,6, conditional SL2-string completions n=7,8,9")
    residuals = {
        4: Counter({3: 1}),
        5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
        8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
        9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
    }
    return source, residuals


def match_record(table: dict[int, tuple[int, int]], predicted: dict[int, list[int]]) -> dict:
    return {"thresholds": [list(table[age]) for age in sorted(table)],
            "layers": {str(age): predicted[age] for age in sorted(predicted)}}


def bounded_threshold_replay(residuals: dict[int, Counter[int]]) -> dict:
    """Stable finite extensions only; the general proof has no threshold bound."""
    pairs = list(itertools.product(range(AUDIT_MIN_THRESHOLD, AUDIT_MAX_THRESHOLD + 1),
                                   repeat=2))
    rows = []
    matches: list[tuple[dict[int, tuple[int, int]], dict]] = []
    for n in range(4, 7):
        age = newborn_age(n)
        previous = list(matches)
        matches = []
        checks = 0
        if n == 4:
            require(age == 0 and not previous, (n, age, previous))
            for pair in pairs:
                checks += 1
                table = {0: pair}
                predicted = predicted_layers(n, table)
                if combined_counter(predicted) == residuals[n]:
                    matches.append((table, match_record(table, predicted)))
        else:
            require(age == n - 4 and previous, (n, age, len(previous)))
            for old_table, old_record in previous:
                for pair in pairs:
                    checks += 1
                    table = {**old_table, age: pair}
                    predicted = predicted_layers(n, table)
                    if combined_counter(predicted) == residuals[n]:
                        matches.append((table, match_record(table, predicted)))
        expected_count = {4: 15, 5: 294, 6: 0}[n]
        require(len(matches) == expected_count, (n, len(matches)))
        rows.append({"order": n, "threshold_window": [AUDIT_MIN_THRESHOLD, AUDIT_MAX_THRESHOLD],
                     "threshold_pairs_per_age": len(pairs),
                     "stable_tables_extended": len(previous),
                     "candidate_tables_checked": checks,
                     "exact_matches_in_window": len(matches),
                     "matches": [record for table, record in matches]})
    return {"orders": [4, 6], "rows": rows,
            "tables_are_extended_stably_from_orders4_through6": True,
            "bounded_enumeration_is_not_the_general_obstruction_proof": True}


def build_saved_target_audit() -> dict:
    """Isolated residual audit; the core exclusion uses only orders four--six."""
    source, residuals = saved_residuals()
    require(residuals[4] == Counter({3: 1}) and
            residuals[5] == Counter({4: 2, 5: 1}) and
            residuals[6] == Counter({5: 3, 6: 2, 7: 1}), residuals)

    comparisons = []
    for n in range(4, AUDIT_REPLAY_MAX_ORDER + 1):
        thresholds = {age: (age, cohort_length(n, age)) for age in active_ages(n)}
        predicted = predicted_layers(n, thresholds)
        observed = combined_counter(predicted)
        missing = residuals[n] - observed
        excess = observed - residuals[n]
        comparisons.append({
            "order": n, "predicted_layers": {str(age): predicted[age] for age in sorted(predicted)},
            "predicted_counter": integer_items(observed),
            "saved_residual_counter": integer_items(residuals[n]),
            "exact_match": observed == residuals[n],
            "missing_from_prediction": integer_items(missing),
            "excess_in_prediction": integer_items(excess),
        })
    require(not any(row["exact_match"] for row in comparisons), comparisons)

    # Closed proof for every pair of integer threshold tables.
    require(birth_layer(0, -2, 0) == birth_layer(0, -1, -1) ==
            birth_layer(0, 0, -2) == 3, "order-four sign classes")
    order5_cases = {
        "f0=-2,h0=0": double_row(0, 1, -2, 0)["layers"],
        "f0=-2,h0=1": double_row(0, 1, -2, 1)["layers"],
        "f0=h0=-1": double_row(0, 1, -1, -1)["layers"],
        "f0=0,h0=-2": double_row(0, 1, 0, -2)["layers"],
        "f0=1,h0=-2": double_row(0, 1, 1, -2)["layers"],
    }
    require(order5_cases == {"f0=-2,h0=0": [3, 3], "f0=-2,h0=1": [4, 4],
                             "f0=h0=-1": [3, 3], "f0=0,h0=-2": [3, 3],
                             "f0=1,h0=-2": [3, 4]}, order5_cases)
    age0_at5 = negative_two_age0_row(5, 1)
    remainder5 = residuals[5] - Counter(age0_at5)
    require(age0_at5 == [4, 4] and remainder5 == Counter({5: 1}), (age0_at5, remainder5))
    require(birth_layer(1, 0, 0) == 5 and
            all(birth_layer(1, f, h) == 5 for f in range(4) for h in range(4)) and
            all(birth_layer(1, f, h) < 5 for f in range(-3, 3) for h in range(-3, 3)
                if f < 0 or h < 0), "order-five age-one forcing")

    age0_h1_at6 = negative_two_age0_row(6, 1)
    age0_at6 = negative_two_age0_row(6, 2)
    require(age0_h1_at6 == [4, 4, 4] and residuals[6][4] == 0 and
            negative_two_age0_row(6, 8) == age0_at6, (age0_h1_at6, age0_at6))
    remainder6 = residuals[6] - Counter(age0_at6)
    newborn_max6 = 2 * anchor(2) + 1
    require(age0_at6 == [5, 5, 5] and remainder6 == Counter({6: 2, 7: 1}) and
            newborn_max6 == 5 < min(remainder6), (age0_at6, remainder6, newborn_max6))
    bounded = bounded_threshold_replay(residuals)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-double-threshold-residual-audit-round140-v1",
            "round": 140, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "core_threshold_obstruction_orders": [4, 6],
            "core_threshold_obstruction_uses_conditional_orders_7_to_9": False,
            "round138_uniform_rule_minimum_failure_order": 4,
            "all_integer_double_threshold_rules_cannot_match_through_order": 6,
            "orders4_and5_are_not_falsifications_of_the_whole_double_threshold_class": True,
            "saved_target_provenance_independently_recomputed": False,
            "bounded_threshold_search_is_not_the_general_proof": True,
            "order10_saved_residual_available": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_source": source,
        "saved_residual_layers": {str(n): integer_items(residuals[n]) for n in sorted(residuals)},
        "uniform_rule_comparisons": comparisons,
        "general_double_threshold_obstruction": {
            "threshold_class": "H_(f,h)=max(0,x-f(a))+max(0,z-h(a)), f,h arbitrary integers",
            "order4": {
                "only_active_age": 0, "base_birth_layer": 5, "saved_layer": 3,
                "equation": "5+min(0,f(0))+min(0,h(0))=3",
                "sign_classes": ["f0=-2,h0>=0", "f0=h0=-1", "f0>=0,h0=-2"],
                "round138_f0_h0": [0, 1], "round138_predicted_layer": 5,
            },
            "order5_after_order4_forcing": {
                "age0_case_rows": order5_cases,
                "only_surviving_sign_class": "f0=-2 and h0>=1",
                "forced_age0_layers": age0_at5,
                "remaining_saved_residual": integer_items(remainder5),
                "newborn_age": 1,
                "newborn_layer": "5+min(0,f(1))+min(0,h(1))",
                "forced_condition": "f(1)>=0 and h(1)>=0",
                "no_condition_on_ages_not_yet_active": True,
            },
            "order6_after_previous_forcing": {
                "age0_if_h0_equals_1": age0_h1_at6,
                "h0_equals_1_contradiction": "the row contains layer 4, which is absent from R_6",
                "forced_age0_layers_if_h0_at_least_2": age0_at6,
                "remaining_saved_residual": integer_items(remainder6),
                "newborn_age": 2, "newborn_layer_upper_bound": newborn_max6,
                "remaining_minimum_layer": min(remainder6),
                "contradiction": "if h0>=2, the newborn age-2 point has layer<=5 but every remaining saved layer is >=6",
                "age1_choice_cannot_repair_the_contradiction": True,
            },
            "minimum_failure_order_after_matching_orders4_and5": 6,
            "general_proof_uses_no_threshold_bound": True,
            "general_proof_uses_no_conditional_saved_target_orders": True,
        },
        "bounded_threshold_replay": bounded,
        "order10_missing_from_saved_targets": True,
        "uniform_rule_is_not_target_compatible": True,
        "double_threshold_class_is_not_a_natural_area_partner": True,
        "original_problem_solved": False,
    }


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--audit-witness", default=str(DEFAULT_AUDIT))
    parser.add_argument("--sha256")
    parser.add_argument("--audit-sha256")
    args = parser.parse_args()
    try:
        main_bytes = Path(args.witness).read_bytes()
        audit_bytes = Path(args.audit_witness).read_bytes()
        main_raw = json.loads(main_bytes)
        audit_raw = json.loads(audit_bytes)
        main_rebuilt = build_analysis()
        audit_rebuilt = build_saved_target_audit()
        require(main_raw == main_rebuilt, "main witness field mismatch")
        require(audit_raw == audit_rebuilt, "audit witness field mismatch")
        require(main_bytes == serialized(main_rebuilt), "main witness byte mismatch")
        require(audit_bytes == serialized(audit_rebuilt), "audit witness byte mismatch")
        if args.sha256:
            require(digest(main_bytes) == args.sha256, "main witness SHA-256 mismatch")
        if args.audit_sha256:
            require(digest(audit_bytes) == args.audit_sha256, "audit witness SHA-256 mismatch")
        output = {
            "field_identical": True, "byte_identical": True,
            "audit_field_identical": True, "audit_byte_identical": True,
            "main_sha256": digest(main_bytes), "audit_sha256": digest(audit_bytes),
            "formula_overflow_positions": 18271,
            "formula_layer_evaluations": 73084,
            "direct_actual_overflow_paths": 131,
            "threshold_rows_checked": 20592,
            "prefix_frozen_rows_checked": 14256,
            "zero_diagonal_tail_increment_rows_checked": 11748,
            "round138_uniform_rule_minimum_failure_order": 4,
            "integer_double_threshold_class_failure_order": 6,
            "bounded_exact_match_counts_at_orders_4_5_6": [15, 294, 0],
            "core_uses_conditional_orders_7_to_9": False,
            "project_module_imported": any(name == "typeb" or name.startswith("typeb.")
                                           for name in sys.modules),
            "target_file_read": False,
            "original_problem_solved": False,
        }
        require(not output["project_module_imported"], "project module contamination")
        print(json.dumps(output, ensure_ascii=False, indent=2))
    except Exception as exc:
        print(f"replay failed: {exc}", file=sys.stderr)
        raise SystemExit(1) from exc


if __name__ == "__main__":
    main()
