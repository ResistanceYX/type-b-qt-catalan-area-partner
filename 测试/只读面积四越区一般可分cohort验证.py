#!/usr/bin/env python3
"""Standard-library independent replay of both round-141 witnesses.

No project module or saved-target file is read. Path words, area cells,
root-filter partitions, separable signatures, stable support extension and all
witness bytes are independently reconstructed. Saved residuals and their
source string are explicit audit inputs; their provenance is not recomputed.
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

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区一般可分cohort.json"
DEFAULT_AUDIT = ROOT / "见证" / "行运动" / "面积四越区一般可分残差有限审计.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
SIGNATURE_MAX_AGE = 8
SIGNATURE_MAX_Z = 10
CENSUS_MAX_ORDER = 8
AUDIT_MAX_ORDER = 9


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




def overflow_records(n: int, *, direct: bool = False) -> list[dict]:
    records = []
    for i, j, age, x, z in overflow_coordinates(n):
        row = {"pair_i": i, "pair_j": j, "age": age, "naive_layer": i + j}
        if direct:
            validate_direct_word(n, i, j, age)
            row["path_word"] = shallow_pair_word(i, j, age)
        records.append(row)
    return records


class ReplayError(ValueError):
    """A separable-cohort, residual-audit or witness check failed."""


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


def validate_age_z(age: int, z: int) -> None:
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0, (age, z))


def validate_residual(residual: Counter[int]) -> None:
    require(type(residual) is Counter and residual, residual)
    require(all(type(key) is int and type(value) is int and value > 0
                for key, value in residual.items()), residual)


def counter_leq(left: Counter[int], right: Counter[int]) -> bool:
    return all(right[key] >= value for key, value in left.items())


def counter_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def signature_values(age: int, z: int, u: list[int] | tuple[int, ...],
                     w: int, curvatures: list[int] | tuple[int, ...]) -> None:
    validate_age_z(age, z)
    require(type(u) in (list, tuple) and len(u) >= z + 1, (z, u))
    require(type(w) is int and type(curvatures) in (list, tuple) and
            len(curvatures) >= max(0, z - 1), (z, w, curvatures))
    require(all(type(value) is int for value in u[:z + 1]), u)
    require(all(type(value) is int for value in curvatures[:max(0, z - 1)]), curvatures)


def signature_layer(age: int, x: int, z: int,
                    u: list[int] | tuple[int, ...], w: int,
                    curvatures: list[int] | tuple[int, ...]) -> int:
    """u_z+w*x+sum_{h=1}^{x-1}(x-h)c_h, independent of r after signing u."""
    validate_xz(x, z)
    signature_values(age, z, u, w, curvatures)
    return u[z] + w * x + sum((x - h) * curvatures[h - 1] for h in range(1, x))


def canonical_tables(age: int, z: int, u: list[int] | tuple[int, ...],
                     w: int, curvatures: list[int] | tuple[int, ...]) -> dict:
    """The A(0)=0 gauge of the complete inverse signature construction."""
    signature_values(age, z, u, w, curvatures)
    A = [0]
    if z >= 1:
        A.append(1 - w)
    for x in range(1, z):
        A.append(2 * A[x] - A[x - 1] - curvatures[x - 1])
    base = 2 * anchor(age) + 1
    B = [base + row - u[row] for row in range(z + 1)]
    return {"A": A, "B": B}


def separable_H(x: int, z: int, A: list[int] | tuple[int, ...],
                B: list[int] | tuple[int, ...]) -> int:
    validate_xz(x, z)
    require(type(A) in (list, tuple) and type(B) in (list, tuple) and
            len(A) >= z + 1 and len(B) >= z + 1, (x, z, A, B))
    require(type(A[x]) is int and type(B[z]) is int, (x, z, A[x], B[z]))
    return A[x] + B[z]


def layer_from_AB(age: int, x: int, z: int,
                  A: list[int] | tuple[int, ...],
                  B: list[int] | tuple[int, ...]) -> int:
    validate_age_z(age, z)
    return 2 * anchor(age) + 1 + x + z - separable_H(x, z, A, B)


def signature_row(age: int, z: int, u: list[int] | tuple[int, ...],
                  w: int, curvatures: list[int] | tuple[int, ...]) -> dict:
    signature_values(age, z, u, w, curvatures)
    tables = canonical_tables(age, z, u, w, curvatures)
    A, B = tables["A"], tables["B"]
    layers = [signature_layer(age, x, z, u, w, curvatures) for x in range(z + 1)]
    require(layers == [layer_from_AB(age, x, z, A, B) for x in range(z + 1)],
            (age, z, layers, tables))
    observed_curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                          for x in range(1, z)]
    require(observed_curvature == list(curvatures[:max(0, z - 1)]),
            (age, z, observed_curvature, curvatures))
    expected_sum = ((z + 1) * u[z] + w * z * (z + 1) // 2 +
                    sum(curvatures[h - 1] * (z - h) * (z - h + 1) // 2
                        for h in range(1, z)))
    require(sum(layers) == expected_sum, (age, z, layers, expected_sum))
    result = {
        "layers": layers, "u": u[z], "w": w if z else None,
        "curvatures": observed_curvature, "A": A, "B": B,
        "tail": layers[-1], "layer_sum": sum(layers),
        "mixed_defect": 0,
    }
    if z:
        previous = signature_row(age, z - 1, u, w, curvatures)
        prefix_increment = u[z] - u[z - 1]
        result["prefix_increment"] = prefix_increment
        require(layers[:-1] == [value + prefix_increment for value in previous["layers"]],
                (age, z, layers, previous["layers"], prefix_increment))
        require(previous["curvatures"] == observed_curvature[:-1],
                (age, z, "curvature freezing"))
        if z >= 2:
            require(observed_curvature[-1] == curvatures[z - 2],
                    (age, z, "new tail curvature"))
    return result


def demo_u(age: int, z: int) -> int:
    validate_age_z(age, z)
    return 2 * age + 1 + z * z - 2 * z


def demo_w(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return age - 2


def demo_curvature(age: int, h: int) -> int:
    require(type(age) is int and age >= 0 and type(h) is int and h >= 1, (age, h))
    return (1 if h % 2 == 0 else -1) * (age + h)


@lru_cache(maxsize=None)
def demo_row(age: int, z: int) -> dict:
    u = [demo_u(age, row) for row in range(z + 1)]
    curvatures = [demo_curvature(age, h) for h in range(1, z)]
    return signature_row(age, z, u, demo_w(age), curvatures)


def row_key(state: dict[int, tuple[int, ...]]) -> tuple:
    return tuple(sorted(state.items()))


def candidate_rows(old: tuple[int, ...] | None, residual: Counter[int]) -> list[tuple[int, ...]]:
    """Complete finite support enumeration; no bound on A, B or the shift."""
    validate_residual(residual)
    if old is not None:
        require(type(old) is tuple and old and
                all(type(value) is int for value in old), old)
    support = sorted(residual)
    if old is None:
        return [(value,) for value in support]
    result = []
    for first in support:
        shift = first - old[0]
        prefix = tuple(value + shift for value in old)
        if not counter_leq(Counter(prefix), residual):
            continue
        for tail in support:
            row = prefix + (tail,)
            if counter_leq(Counter(row), residual):
                result.append(row)
    return result


def combine_exact(ages: tuple[int, ...], candidates: dict[int, list[tuple[int, ...]]],
                  residual: Counter[int]) -> list[dict[int, tuple[int, ...]]]:
    """Recursive capacity merge, exactly equivalent to the full Cartesian product."""
    require(set(candidates) == set(ages), (ages, candidates.keys()))
    result = []

    def visit(position: int, remaining: Counter[int],
              chosen: dict[int, tuple[int, ...]]) -> None:
        if position == len(ages):
            if not +remaining:
                result.append(chosen.copy())
            return
        age = ages[position]
        for row in candidates[age]:
            count = Counter(row)
            if counter_leq(count, remaining):
                chosen[age] = row
                visit(position + 1, remaining - count, chosen)
                del chosen[age]

    visit(0, residual, {})
    return result


def formula_path_certificate() -> dict:
    positions = births = evaluations = 0
    for n in range(4, FORMULA_MAX_ORDER + 1):
        records = overflow_records(n)
        require(len(records) == sum(cohort_length(n, age) for age in active_ages(n)),
                (n, len(records)))
        for record in records:
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = anchor(age)
            x, z = i - r, j - r - 1
            validate_xz(x, z)
            require(n == birth_order(age) + z and
                    z == cohort_length(n, age) - 1 and record["naive_layer"] == i + j,
                    (n, i, j, age, x, z))
            row = demo_row(age, z)
            observed = signature_layer(age, x, z,
                                       [demo_u(age, k) for k in range(z + 1)],
                                       demo_w(age),
                                       [demo_curvature(age, h) for h in range(1, z)])
            require(observed == row["layers"][x] ==
                    layer_from_AB(age, x, z, row["A"], row["B"]),
                    (n, i, j, age, observed))
            positions += 1
            evaluations += 1
            births += z == 0
    require((positions, evaluations, births) == (18271, 18271, 30),
            (positions, evaluations, births))
    return {"orders": [4, FORMULA_MAX_ORDER], "overflow_positions": positions,
            "cohort_birth_positions": births, "layer_evaluations": evaluations,
            "saved_target_read": False}


def direct_path_certificate() -> dict:
    positions = evaluations = 0
    for n in range(4, DIRECT_MAX_ORDER + 1):
        for record in overflow_records(n, direct=True):
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = anchor(age)
            x, z = i - r, j - r - 1
            row = demo_row(age, z)
            require(row["layers"][x] == layer_from_AB(age, x, z, row["A"], row["B"]),
                    (n, record["path_word"]))
            positions += 1
            evaluations += 1
    require((positions, evaluations) == (131, 131), (positions, evaluations))
    return {"orders": [4, DIRECT_MAX_ORDER], "actual_overflow_paths": positions,
            "layer_evaluations": evaluations,
            "actual_path_area_cells_and_partition_inverse_checked_by_round121_engine": True,
            "saved_target_read": False}


def signature_certificate() -> dict:
    rows = positions = prefix_edges = curvature_entries = frozen = births = 0
    nonzero_curvatures = positive_curvatures = 0
    custom = signature_row(2, 3, [4, 0, 9, 3], -2, [3, -5])
    require(custom["layers"] == [3, 1, 2, -2] and custom["A"] == [0, 3, 3, 8] and
            custom["B"] == [1, 6, -2, 5], custom)
    for age in range(SIGNATURE_MAX_AGE + 1):
        for z in range(SIGNATURE_MAX_Z + 1):
            row = demo_row(age, z)
            A, B = row["A"], row["B"]
            for x in range(z + 1):
                require(separable_H(x, z, A, B) == A[x] + B[z], (age, z, x))
            for gauge in (-7, 0, 11):
                shifted_A = [value + gauge for value in A]
                shifted_B = [value - gauge for value in B]
                require(all(layer_from_AB(age, x, z, shifted_A, shifted_B) ==
                            row["layers"][x] for x in range(z + 1)),
                        (age, z, gauge, "gauge"))
            if z:
                prefix_edges += z
                frozen += len(row["curvatures"]) - (1 if z >= 2 else 0)
            else:
                births += 1
            rows += 1
            positions += z + 1
            curvature_entries += len(row["curvatures"])
            nonzero_curvatures += sum(value != 0 for value in row["curvatures"])
            positive_curvatures += sum(value > 0 for value in row["curvatures"])
    return {"ages": [0, SIGNATURE_MAX_AGE], "z_values": [0, SIGNATURE_MAX_Z],
            "rows_checked": rows, "positions_checked": positions,
            "birth_rows_checked": births, "prefix_T_i_edges_checked": prefix_edges,
            "curvature_entries_checked": curvature_entries,
            "old_curvature_components_frozen_checked": frozen,
            "nonzero_curvature_components_checked": nonzero_curvatures,
            "positive_curvature_components_checked": positive_curvatures,
            "custom_inverse_example": custom, "saved_target_read": False}


def synthetic_support_certificate() -> dict:
    """A target-free finite input for the general support-extension engine."""
    residual = Counter({2: 3, 4: 2, 5: 1})
    old = {0: (2, 4), 1: (5,), 2: None}
    ages = (0, 1, 2)
    candidates = {age: candidate_rows(old[age], residual) for age in ages}
    recursive = combine_exact(ages, candidates, residual)
    direct = []
    for rows in itertools.product(*(candidates[age] for age in ages)):
        joined = Counter(itertools.chain.from_iterable(rows))
        if joined == residual:
            direct.append({age: rows[index] for index, age in enumerate(ages)})
    require(recursive == direct, (recursive, direct))
    require(recursive, "synthetic example must have a completion")
    return {"residual": counter_items(residual),
            "old_rows": {str(age): list(old[age]) if old[age] is not None else None
                         for age in ages},
            "candidate_counts": {str(age): len(candidates[age]) for age in ages},
            "cartesian_candidates": math_prod(len(candidates[age]) for age in ages),
            "exact_completions": len(recursive),
            "recursive_equals_direct_cartesian": True,
            "saved_target_read": False}


def math_prod(values) -> int:
    result = 1
    for value in values:
        result *= value
    return result


def build_analysis() -> dict:
    """Build only target-free separable-cohort certificates."""
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    signatures = signature_certificate()
    synthetic = synthetic_support_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-separable-cohorts-round141-v1",
            "round": 141, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorem": False,
            "general_separable_signature_proved": True,
            "zero_mixed_defect_class_not_excluded_by_main_witness": True,
            "finite_saved_target_audit_in_main_witness": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "domain": "x=i-r, z=j-r-1, 0<=x<=z, r=max(2,a), n=a+r+2+z",
            "rule": "H(x,z,a)=A(x,a)+B(z,a), equivalently every zero-mixed-defect rule",
            "layers": "k_z(x)=u_z+w*x+sum_{h=1}^{x-1}(x-h)c_h",
            "prefix_transport": "k_z(x)-k_{z-1}(x)=u_z-u_{z-1}, independent of x",
            "curvature": "c_x=k_z(x+1)-2k_z(x)+k_z(x-1) is born at z=x+1 and then frozen",
            "tail": "k_z(z)=u_z+w*z+sum_{h=1}^{z-1}(z-h)c_h",
            "sum": "S_z=(z+1)u_z+w*z(z+1)/2+sum_{h=1}^{z-1}c_h*binomial(z-h+1,2)",
            "inverse_gauge": "A(0)=0, A(1)=1-w, A(x+1)=2A(x)-A(x-1)-c_x; B(z)=2r+1+z-u_z",
            "support_extension": "old prefix is old+delta; delta and the new tail are enumerated from residual support",
            "no_parameter_bound": "support enumeration is finite and exhaustive for every finite residual multiset",
        },
        "formula_path_certificate": formula,
        "direct_path_certificate": direct,
        "signature_certificate": signatures,
        "synthetic_support_certificate": synthetic,
        "summary": {
            "formula_overflow_positions": formula["overflow_positions"],
            "direct_actual_overflow_paths": direct["actual_overflow_paths"],
            "signature_rows_checked": signatures["rows_checked"],
            "signature_positions_checked": signatures["positions_checked"],
            "synthetic_exact_completions": synthetic["exact_completions"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_result_is_only_general_separable_signature_and_support_extension": True,
            "finite_windows_are_replay_not_theorem_bounds": True,
            "saved_residual_completion_is_not_in_main_witness": True,
            "no_independent_path_geometry_selects_A_or_B": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


EXPLICIT_HISTORY = {
    4: {0: (3,)},
    5: {0: (4, 4), 1: (5,)},
    6: {0: (5, 5, 5), 1: (6, 6), 2: (7,)},
    7: {0: (7, 7, 7, 6), 1: (8, 8, 7), 2: (8, 9)},
    8: {0: (9, 9, 9, 8, 9), 1: (10, 10, 9, 11),
        2: (10, 11, 7), 3: (7,)},
    9: {0: (11, 11, 11, 10, 11, 8), 1: (12, 12, 11, 13, 8),
        2: (11, 12, 8, 12), 3: (13, 14)},
}




def saved_residuals() -> tuple[str, dict[int, Counter[int]]]:
    # Explicit audit inputs only; no saved-target file is read.
    source = 'adjacent committed source_data records: published/cyclic n<=4, reported direct-computation n=5,6, conditional SL2-string completions n=7,8,9'
    residuals = {
        4: Counter({3: 1}),
        5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
        8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
        9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
    }
    return source, residuals


def saved_residuals_for_audit() -> tuple[str, dict[int, Counter[int]]]:
    return saved_residuals()


def reachable_census(residuals: dict[int, Counter[int]], max_order: int = CENSUS_MAX_ORDER) -> tuple[list[dict], dict[int, list[dict]]]:
    """Count reachable current row tables, not complete historical rule tables."""
    require(type(max_order) is int and 4 <= max_order <= 8, max_order)
    initial = candidate_rows(None, residuals[4])
    states = [{0: row} for row in initial]
    states_by_order = {4: states}
    records = [{"order": 4, "previous_reachable_current_row_states": 0,
                "raw_exact_transitions": len(states),
                "reachable_current_row_states": len(states),
                "candidate_rows_generated": len(initial),
                "distinct_candidate_rows_by_age": {"0": len(initial)}}]
    for n in range(5, max_order + 1):
        residual = residuals[n]
        ages = active_ages(n)
        raw_states = []
        candidate_total = 0
        distinct_candidates = {age: set() for age in ages}
        for previous in states_by_order[n - 1]:
            candidates = {}
            for age in ages:
                old = previous.get(age)
                rows = candidate_rows(old, residual)
                candidates[age] = rows
                candidate_total += len(rows)
                distinct_candidates[age].update(rows)
            raw_states.extend(combine_exact(ages, candidates, residual))
        unique = {row_key(state): state for state in raw_states}
        states = [unique[key] for key in sorted(unique)]
        states_by_order[n] = states
        records.append({
            "order": n, "previous_reachable_current_row_states": len(states_by_order[n - 1]),
            "raw_exact_transitions": len(raw_states),
            "reachable_current_row_states": len(states),
            "candidate_rows_generated": candidate_total,
            "distinct_candidate_rows_by_age": {str(age): len(distinct_candidates[age])
                                               for age in ages},
        })
    expected = {4: 1, 5: 3, 6: 48, 7: 1382, 8: 84025}
    for row in records:
        require(row["reachable_current_row_states"] == expected[row["order"]], row)
    return records, states_by_order


def history_signatures(history: dict[int, dict[int, tuple[int, ...]]]) -> dict:
    """Recover the complete gauge-invariant signature and canonical A,B table."""
    max_order = max(history)
    records = {}
    for age in sorted(history[max_order]):
        first_order = birth_order(age)
        max_z = max_order - first_order
        require(max_z >= 0 and all(first_order + z in history for z in range(max_z + 1)),
                (age, first_order, max_z))
        rows = [history[first_order + z][age] for z in range(max_z + 1)]
        require(all(len(row) == z + 1 for z, row in enumerate(rows)), (age, rows))
        u = [row[0] for row in rows]
        w = rows[1][1] - rows[1][0] if max_z >= 1 else 0
        curvatures = []
        for x in range(1, max_z):
            values = [row[x + 1] - 2 * row[x] + row[x - 1]
                      for row in rows[x + 1:]]
            require(values and len(set(values)) == 1, (age, x, values))
            curvatures.append(values[0])
        canonical = signature_row(age, max_z, u, w, curvatures)
        for z, row in enumerate(rows):
            require(signature_row(age, z, u, w, curvatures)["layers"] == list(row),
                    (age, z, row))
        records[str(age)] = {"birth_order": first_order, "max_z": max_z,
                             "u": u, "w": w, "newborn_curvatures": curvatures,
                             "A": canonical["A"], "B": canonical["B"]}
    return records


def explicit_history_certificate(residuals: dict[int, Counter[int]],
                                 states_by_order: dict[int, list[dict]]) -> dict:
    rows = []
    path_records = []
    for n in range(4, AUDIT_MAX_ORDER + 1):
        state = EXPLICIT_HISTORY[n]
        require(set(state) == set(active_ages(n)), (n, state.keys()))
        require(all(len(state[age]) == cohort_length(n, age) for age in state),
                (n, state))
        if n <= CENSUS_MAX_ORDER:
            require(row_key(state) in {row_key(item) for item in states_by_order[n]},
                    (n, "explicit state absent from exhaustive census"))
        joined = Counter(itertools.chain.from_iterable(state.values()))
        require(joined == residuals[n], (n, joined, residuals[n]))
        direct_paths = overflow_records(n, direct=True)
        require(len(direct_paths) == sum(residuals[n].values()), (n, len(direct_paths)))
        for record in direct_paths:
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = anchor(age)
            x, z = i - r, j - r - 1
            layer = state[age][x]
            path_records.append({"order": n, "pair_i": i, "pair_j": j, "age": age,
                                 "x": x, "z": z, "layer": layer,
                                 "path_word": record["path_word"]})
        rows.append({"order": n, "layers": {str(age): list(state[age]) for age in sorted(state)},
                     "residual_counter": counter_items(joined)})
    require(Counter(record["layer"] for record in path_records) ==
            Counter(itertools.chain.from_iterable(residuals[n].elements() for n in range(4, 10))),
            "explicit path records")
    signatures = history_signatures(EXPLICIT_HISTORY)
    for record in path_records:
        signature = signatures[str(record["age"])]
        require(layer_from_AB(record["age"], record["x"], record["z"],
                              signature["A"], signature["B"]) == record["layer"], record)
    age0 = signatures["0"]
    require(age0["newborn_curvatures"] == [0, -1, 2, -4] and
            sum(value != 0 for value in age0["newborn_curvatures"]) >= 2 and
            any(value > 0 for value in age0["newborn_curvatures"]), age0)
    return {"orders": [4, AUDIT_MAX_ORDER], "rows": rows,
            "canonical_signatures": signatures, "actual_path_records": path_records,
            "total_actual_overflow_paths_represented": len(path_records),
            "every_mixed_defect_is_zero_by_A_plus_B_form": True,
            "age0_has_multiple_nonzero_and_positive_curvatures": True,
            "outside_round140_single_hinge_curvature_class": True,
            "orders7_through9_are_conditional_saved_targets": True}


def fixed_parent_order9_certificate(residual: Counter[int]) -> dict:
    """Exhaust only the stated order-eight parent, not all order-nine histories."""
    parent = EXPLICIT_HISTORY[8]
    ages = active_ages(9)
    require(set(parent) == set(ages), (parent, ages))
    candidates = {age: candidate_rows(parent[age], residual) for age in ages}
    recursive = combine_exact(ages, candidates, residual)
    cartesian = 0
    direct = 0
    for rows in itertools.product(*(candidates[age] for age in ages)):
        cartesian += 1
        joined = Counter(itertools.chain.from_iterable(rows))
        direct += joined == residual
    require(len(recursive) == direct == 90 and cartesian == 51000,
            (len(recursive), direct, cartesian))
    require({str(age): len(candidates[age]) for age in ages} ==
            {"0": 10, "1": 15, "2": 10, "3": 34}, candidates)
    require(recursive[0] == EXPLICIT_HISTORY[9] and len(recursive) > 1,
            (recursive[0], EXPLICIT_HISTORY[9]))
    first, second = recursive[0], recursive[1]
    require(first != second and first[3] == (13, 14) and second[3] == (14, 13) and
            all(first[age] == second[age] for age in (0, 1, 2)), (first, second))
    return {"scope": "only EXPLICIT_HISTORY order-eight parent",
            "parent_layers": {str(age): list(parent[age]) for age in sorted(parent)},
            "candidate_counts": {str(age): len(candidates[age]) for age in sorted(ages)},
            "cartesian_candidates": cartesian, "exact_completions": len(recursive),
            "recursive_equals_direct_cartesian": True,
            "all_completions": [{"layers": {str(age): list(state[age]) for age in sorted(state)}}
                                for state in recursive],
            "first_two_differ_only_by_age3_orientation": True,
            "whole_order9_class_exhausted": False,
            "nonunique_extension_and_nonidentified_signature": True}


def build_saved_target_audit() -> dict:
    """Isolated finite residual audit; positive completion is not an arbitrary-order theorem."""
    source, residuals = saved_residuals()
    require(residuals[4] == Counter({3: 1}) and
            residuals[5] == Counter({4: 2, 5: 1}) and
            residuals[6] == Counter({5: 3, 6: 2, 7: 1}) and
            residuals[7] == Counter({6: 1, 7: 4, 8: 3, 9: 1}) and
            residuals[8] == Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}) and
            residuals[9] == Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}), residuals)
    census, states_by_order = reachable_census(residuals)
    explicit = explicit_history_certificate(residuals, states_by_order)
    fixed_parent = fixed_parent_order9_certificate(residuals[9])
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-separable-residual-audit-round141-v1",
            "round": 141, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "orders7_through9_conditional_saved_targets_used": True,
            "global_reachable_current_row_state_census_orders": [4, 8],
            "order9_whole_class_census_performed": False,
            "explicit_zero_defect_completion_orders": [4, 9],
            "general_separable_class_excluded_through_order9": False,
            "nonzero_mixed_defect_forced_by_saved_residuals": False,
            "order10_saved_residual_available": False,
            "minimum_failure_order_of_general_separable_class_determined": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_source": source,
        "saved_residual_layers": {str(n): counter_items(residuals[n]) for n in sorted(residuals)},
        "global_current_row_state_census": {
            "rows": census,
            "meaning": "distinct current-order layer tables reachable by some stable history; not historical rule counts",
            "deduplicating_current_states_preserves_future_reachability": True,
            "no_order9_global_exhaustion_claimed": True,
        },
        "explicit_zero_mixed_defect_completion": explicit,
        "fixed_parent_order9_exhaustion": fixed_parent,
        "conclusion": {
            "general_separable_class_has_explicit_completion_through_order9": True,
            "saved_residuals_do_not_force_nonzero_mixed_defect": True,
            "round140_double_threshold_obstruction_is_only_a_subclass_obstruction": True,
            "finite_completion_does_not_identify_actual_target_rule": True,
            "original_problem_solved": False,
        },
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
            "direct_actual_overflow_paths": 131,
            "signature_rows_checked": 99,
            "reachable_current_row_states_at_orders_4_through8": [1, 3, 48, 1382, 84025],
            "explicit_zero_defect_completion_through_order": 9,
            "explicit_actual_overflow_paths": 49,
            "fixed_parent_order9_exact_completions": 90,
            "whole_order9_class_exhausted": False,
            "nonzero_mixed_defect_forced": False,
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
