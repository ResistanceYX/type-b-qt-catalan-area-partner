#!/usr/bin/env python3
"""Standard-library independent replay of both round-139 witnesses.

No project module or saved-target file is read.  Saved residuals and their
source string are explicit audit inputs; their provenance is not recomputed.
The bounded threshold search corroborates, but does not prove, the general
integer-threshold obstruction.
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
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区对角阈值族.json"
DEFAULT_AUDIT = ROOT / "见证" / "行运动" / "面积四越区对角阈值残差有限审计.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_AGE = 12
MAX_Z = 16
MIN_THRESHOLD = -4
MAX_THRESHOLD = 16


class ReplayError(ValueError):
    pass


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


def cohort_length(n: int, age: int) -> int:
    require(type(n) is int and n >= 4 and type(age) is int and age >= 0, (n, age))
    return max(0, n - birth_order(age) + 1)


def base_layer_sum(age: int, z: int) -> int:
    return (z + 1) * (4 * anchor(age) + 2 + 3 * z) // 2


def threshold_H(x: int, threshold: int) -> int:
    require(type(x) is int and x >= 0 and type(threshold) is int, (x, threshold))
    return max(0, x - threshold)


def closed_form_deviation(z: int, threshold: int) -> int:
    require(type(z) is int and z >= 0 and type(threshold) is int, (z, threshold))
    if threshold < 0:
        return (z + 1) * (z - 2 * threshold) // 2
    if threshold <= z:
        return (z - threshold + 1) * (z - threshold) // 2
    return 0


@lru_cache(maxsize=None)
def threshold_row(age: int, z: int, threshold: int) -> dict:
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0 and
            type(threshold) is int, (age, z, threshold))
    r = anchor(age)
    corrections = [max(0, x - threshold) for x in range(z + 1)]
    layers = [2 * r + 1 + x + z - corrections[x] for x in range(z + 1)]
    require(layers == [2 * r + 1 + z + min(x, threshold)
                       for x in range(z + 1)], (age, z, threshold))
    eta = max(0, z - threshold)
    tau = 2 * r + 1 + z + min(z, threshold)
    require(tau == 2 * r + 2 * z + 1 - eta == layers[-1], (age, z, threshold))
    deviation = sum(corrections)
    require(deviation == closed_form_deviation(z, threshold), (z, threshold))
    curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                 for x in range(1, z)]
    require(curvature == [-1 if 1 <= threshold < z and x == threshold else 0
                          for x in range(1, z)], (age, z, threshold, curvature))
    plateau = max(1, min(z + 1, z - threshold + 1))
    require(layers.count(layers[-1]) == plateau, (age, z, threshold))
    result = {
        "H": corrections, "layers": layers, "eta": eta, "tau": tau,
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation, "curvature": curvature,
        "plateau_multiplicity": plateau,
    }
    require(result["layer_sum"] == result["base_layer_sum"] - deviation, result)
    if z:
        previous = threshold_row(age, z - 1, threshold)
        result["g"] = tau - previous["tau"]
        require(result["g"] == (2 if 1 <= z <= threshold else 1), (age, z, threshold))
        require(layers[:-1] == [value + 1 for value in previous["layers"]],
                (age, z, threshold))
    return result


def independent_uniform_row(age: int, z: int) -> dict:
    r = anchor(age)
    corrections = [max(0, x - age) for x in range(z + 1)]
    layers = [2 * r + 1 + x + z - corrections[x] for x in range(z + 1)]
    deviation = (z - age) * (z - age + 1) // 2 if z > age else 0
    result = {
        "H": corrections, "layers": layers,
        "eta": max(0, z - age), "tau": 2 * r + 1 + z + min(z, age),
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation,
        "curvature": [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                      for x in range(1, z)],
        "plateau_multiplicity": max(1, z - age + 1),
    }
    return result


def uniform_row(age: int, z: int) -> dict:
    row = threshold_row(age, z, age)
    previous = independent_uniform_row(age, z)
    for key in ("H", "layers", "eta", "tau", "layer_sum", "base_layer_sum",
                "sum_deviation", "curvature", "plateau_multiplicity"):
        require(row[key] == previous[key], (age, z, key))
    return row


def birth_layer(age: int, threshold: int) -> int:
    value = threshold_row(age, 0, threshold)["layers"][0]
    require(value == 2 * anchor(age) + 1 + min(0, threshold) <=
            2 * anchor(age) + 1, (age, threshold))
    return value


def forced_age0_row(n: int) -> list[int]:
    require(type(n) is int and n >= 4, n)
    layers = threshold_row(0, n - 4, -2)["layers"]
    require(layers == [n - 1] * (n - 3), (n, layers))
    return layers


def predicted_layers(n: int, thresholds: dict[int, int]) -> dict[int, list[int]]:
    require(type(thresholds) is dict and set(thresholds) == set(active_ages(n)),
            (n, thresholds))
    return {age: threshold_row(age, cohort_length(n, age) - 1, thresholds[age])["layers"]
            for age in active_ages(n)}


def combined_counter(rows: dict[int, list[int]]) -> Counter[int]:
    return Counter(itertools.chain.from_iterable(rows.values()))


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def threshold_tables() -> tuple[tuple[str, Callable[[int], int]], ...]:
    return (
        ("uniform_f_equals_age", lambda age: age),
        ("constant_negative_two", lambda age: -2),
        ("constant_zero", lambda age: 0),
        ("constant_five", lambda age: 5),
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
        for i, j, age, x, z in overflow_coordinates(n):
            for name, function in threshold_tables():
                threshold = function(age)
                observed = i + j - max(0, x - threshold)
                expected = threshold_row(age, z, threshold)["layers"][x]
                require(observed == expected == 2 * anchor(age) + 1 + x + z -
                        max(0, x - threshold), (n, i, j, age, threshold))
                if name == "uniform_f_equals_age":
                    require(observed == uniform_row(age, z)["layers"][x] and
                            max(0, x - threshold) == max(0, i - anchor(age) - age),
                            (n, i, j, age))
                by_rule[name] += 1
                evaluations += 1
            births += z == 0
            positions += 1
    require(positions == 18271 and evaluations == 73084, (positions, evaluations))
    return {
        "orders": [4, FORMULA_MAX_ORDER], "overflow_positions": positions,
        "cohort_birth_positions": births, "layer_evaluations": evaluations,
        "evaluations_by_rule": dict(sorted(by_rule.items())),
        "all_four_rules_checked_on_every_formula_position": True,
        "uniform_rule_identified_with_round138": True,
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    positions = evaluations = 0
    for n in range(4, DIRECT_MAX_ORDER + 1):
        for i, j, age, x, z in overflow_coordinates(n):
            validate_direct_word(n, i, j, age)
            for name, function in threshold_tables():
                threshold = function(age)
                observed = i + j - max(0, x - threshold)
                expected = threshold_row(age, z, threshold)["layers"][x]
                require(observed == expected, (n, i, j, age, name))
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
    negative_curvature_rows = uniform_rows = forced_rows = 0
    examples = []
    wanted = {(0, 3, -2), (0, 3, 0), (2, 5, -2), (2, 5, 0),
              (2, 5, 2), (2, 5, 4), (2, 5, 8)}
    for age in range(MAX_AGE + 1):
        for z in range(MAX_Z + 1):
            for threshold in range(MIN_THRESHOLD, MAX_THRESHOLD + 1):
                row = threshold_row(age, z, threshold)
                naive_layers = [2 * anchor(age) + 1 + x + z - max(0, x - threshold)
                                for x in range(z + 1)]
                require(row["layers"] == naive_layers and
                        row["sum_deviation"] == sum(row["H"]), (age, z, threshold))
                if z == 0:
                    births += 1
                    require(birth_layer(age, threshold) == row["layers"][0] <=
                            2 * anchor(age) + 1, (age, threshold))
                if threshold == age:
                    uniform_rows += 1
                    require(uniform_row(age, z) == row, (age, z))
                if age == 0 and threshold == -2:
                    forced_rows += 1
                    require(row["layers"] == forced_age0_row(z + 4), (z, row))
                rows += 1
                positions += z + 1
                prefix_edges += z
                curvature_entries += len(row["curvature"])
                negative_curvature_rows += any(row["curvature"])
                key = (age, z, threshold)
                if key in wanted:
                    examples.append({"age": age, "z": z, "threshold": threshold,
                                     **{name: row[name] for name in
                                        ("H", "layers", "eta", "tau", "g", "layer_sum",
                                         "sum_deviation", "curvature", "plateau_multiplicity")
                                        if name in row}})
    require(len(examples) == len(wanted), examples)
    return {
        "ages": [0, MAX_AGE], "z_values": [0, MAX_Z],
        "thresholds": [MIN_THRESHOLD, MAX_THRESHOLD],
        "rows_checked": rows, "positions_checked": positions,
        "birth_rows_checked": births, "prefix_T_i_edges_checked": prefix_edges,
        "curvature_entries_checked": curvature_entries,
        "rows_with_one_negative_curvature_checked": negative_curvature_rows,
        "round138_uniform_rows_identified": uniform_rows,
        "forced_negative_two_age0_rows_checked": forced_rows,
        "examples": examples, "saved_target_read": False,
    }


def build_analysis() -> dict:
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    cohorts = cohort_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-diagonal-thresholds-round139-v1",
            "round": 139, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorem": False,
            "arbitrary_integer_threshold_cohorts_proved": True,
            "round138_uniform_rule_is_threshold_age": True,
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
            "threshold_table": "f is an arbitrary integer-valued function of age a",
            "H": "H_f=max(0,x-f(a))",
            "layers": "k_z(x)=2*r+1+z+min(x,f(a))",
            "eta_tau": "eta_z=max(0,z-f); tau_z=2*r+1+z+min(z,f)",
            "g": "g_z=2 exactly when 1<=z<=f, and g_z=1 otherwise",
            "sum": "S_z=S_z^0-D_z(f), with D_z(f)=sum_x max(0,x-f)",
            "negative_threshold_deviation": "D_z(f)=(z+1)(z-2f)/2 when f<0",
            "nonnegative_threshold_deviation": "D_z(f)=binomial(z-f+1,2) when 0<=f<=z, and 0 when f>z",
            "curvature": "the only possible nonzero second difference is c_f=-1 when 1<=f<z",
            "plateau_multiplicity": "max(1,min(z+1,z-f+1))",
            "transport": "T_i adds 1 to every old prefix layer and T_g adds g_z to the old tail",
            "birth_layer": "2*r+1+min(0,f)<=2*r+1",
            "forced_negative_two_age0": "if f(0)=-2, the order-n age-0 cohort is [n-1] repeated n-3 times",
            "uniform_special_case": "f(a)=a recovers H*=max(0,x-a) and every round-138 cohort formula",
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
            "round138_uniform_rows_identified": cohorts["round138_uniform_rows_identified"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_result_is_only_the_threshold_family_formulas": True,
            "finite_windows_are_replay_not_theorem_bounds": True,
            "saved_residual_exclusion_is_not_in_main_witness": True,
            "no_independent_path_geometry_selects_a_threshold_table": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def explicit_residuals() -> tuple[str, dict[int, Counter[int]]]:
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


def bounded_threshold_replay(residuals: dict[int, Counter[int]]) -> dict:
    rows = []
    for n in range(4, 7):
        ages = active_ages(n)
        matches = []
        for values in itertools.product(range(-4, 7), repeat=len(ages)):
            thresholds = dict(zip(ages, values))
            predicted = predicted_layers(n, thresholds)
            if combined_counter(predicted) == residuals[n]:
                matches.append({"thresholds": list(values),
                                "layers": {str(age): predicted[age] for age in ages}})
        require(len(matches) == {4: 1, 5: 7, 6: 0}[n], (n, len(matches)))
        rows.append({"order": n, "threshold_window": [-4, 6],
                     "threshold_tuples_checked": 11 ** len(ages),
                     "exact_matches_in_window": len(matches), "matches": matches})
    return {"orders": [4, 6], "rows": rows,
            "bounded_enumeration_is_not_the_general_obstruction_proof": True}


def build_saved_target_audit() -> dict:
    source, residuals = explicit_residuals()
    comparisons = []
    for n in range(4, 10):
        thresholds = {age: age for age in active_ages(n)}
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
    order4_layer = birth_layer(0, -2)
    require(order4_layer == 3 and birth_layer(0, 0) == 5, order4_layer)
    age0_at5 = forced_age0_row(5)
    remainder5 = residuals[5] - Counter(age0_at5)
    require(age0_at5 == [4, 4] and remainder5 == Counter({5: 1}), remainder5)
    require(all(birth_layer(1, threshold) == 5 for threshold in range(0, 8)) and
            all(birth_layer(1, threshold) < 5 for threshold in range(-8, 0)),
            "order-five threshold forcing")
    age0_at6 = forced_age0_row(6)
    remainder6 = residuals[6] - Counter(age0_at6)
    newborn_max6 = 2 * anchor(2) + 1
    require(age0_at6 == [5, 5, 5] and remainder6 == Counter({6: 2, 7: 1}) and
            newborn_max6 == 5 < min(remainder6), (age0_at6, remainder6))
    bounded = bounded_threshold_replay(residuals)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-diagonal-threshold-residual-audit-round139-v1",
            "round": 139, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "core_threshold_obstruction_orders": [4, 6],
            "core_threshold_obstruction_uses_conditional_orders_7_to_9": False,
            "round138_uniform_rule_minimum_failure_order": 4,
            "all_nonnegative_threshold_rules_minimum_failure_order": 4,
            "all_integer_threshold_rules_cannot_match_through_order": 6,
            "orders4_and5_are_not_falsifications_of_the_whole_integer_threshold_class": True,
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
        "general_threshold_obstruction": {
            "threshold_class": "H_f=max(0,x-f(a)), f(a) arbitrary integers",
            "order4": {
                "only_active_age": 0, "base_birth_layer": 5, "saved_layer": 3,
                "equation": "5+min(0,f(0))=3", "forced_f0": -2,
                "round138_f0": 0, "round138_predicted_layer": 5,
                "all_nonnegative_f0_predict_layer": 5,
            },
            "order5_after_order4_forcing": {
                "forced_age0_layers": age0_at5,
                "remaining_saved_residual": integer_items(remainder5),
                "newborn_age": 1, "newborn_layer": "5+min(0,f(1))",
                "forced_condition": "f(1)>=0",
                "no_condition_on_ages_not_yet_active": True,
            },
            "order6_after_previous_forcing": {
                "forced_age0_layers": age0_at6,
                "remaining_saved_residual": integer_items(remainder6),
                "newborn_age": 2, "newborn_layer_upper_bound": newborn_max6,
                "remaining_minimum_layer": min(remainder6),
                "contradiction": "the newborn age-2 point has layer<=5, but every remaining saved layer is >=6",
                "age1_choice_cannot_repair_the_contradiction": True,
            },
            "minimum_failure_order_after_matching_orders4_and5": 6,
            "general_proof_uses_no_threshold_bound": True,
            "general_proof_uses_no_conditional_saved_target_orders": True,
        },
        "bounded_threshold_replay": bounded,
        "order10_missing_from_saved_targets": True,
        "uniform_rule_is_not_target_compatible": True,
        "threshold_class_is_not_a_natural_area_partner": True,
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
            "threshold_rows_checked": 4641,
            "round138_uniform_rule_minimum_failure_order": 4,
            "integer_threshold_class_failure_order": 6,
            "bounded_exact_match_counts_at_orders_4_5_6": [1, 7, 0],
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
