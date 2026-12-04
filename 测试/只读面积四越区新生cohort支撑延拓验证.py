#!/usr/bin/env python3
"""Standard-library independent replay of both round-134 witnesses.

No project module or saved-target file is read. Saved target order coverage and
residuals are explicit audit inputs; their provenance is not recomputed here.
The synthetic order-ten residual in the main witness is not a target prediction.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区新生cohort支撑延拓.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区新生cohort支撑延拓有限审计.json"
FORMULA_MAX_ORDER = 60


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


def total_capacity(n: int) -> int:
    return sum(cohort_length(n, age) for age in range(n + 1))


def newborn_age(n: int) -> int | None:
    births = [age for age in active_ages(n) if birth_order(age) == n]
    require(len(births) <= 1, (n, births))
    return births[0] if births else None


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def validate_residual(residual: Counter[int], required_total: int | None = None) -> None:
    require(type(residual) is Counter and residual and
            all(type(k) is int and type(v) is int and v > 0 for k, v in residual.items()), residual)
    if required_total is not None:
        require(sum(residual.values()) == required_total, (residual, required_total))


def validate_table(age: int, table: dict) -> int:
    require(type(table) is dict and set(table) == {"A", "B", "D"}, table)
    lengths = {len(values) for values in table.values()}
    require(len(lengths) == 1, table)
    length = lengths.pop()
    require(length >= 1 and table["D"][0] == 0, table)
    require(all(type(values) is tuple and all(type(x) is int for x in values)
                for values in table.values()), table)
    return length


def layers_at(age: int, z: int, table: dict) -> list[int]:
    length = validate_table(age, table)
    require(type(z) is int and 0 <= z < length, (age, z, table))
    r = anchor(age)
    return [2 * r + 1 + x + z - table["A"][x] - table["B"][z] - x * table["D"][z]
            for x in range(z + 1)]


def validate_completion(n: int, previous: dict) -> None:
    require(type(previous) is dict and set(previous) == set(active_ages(n)), previous)
    for age, table in previous.items():
        require(validate_table(age, table) == cohort_length(n, age), (n, age, table))


def second_differences(values) -> list[int]:
    return [values[x + 1] - 2 * values[x] + values[x - 1]
            for x in range(1, len(values) - 1)]


def shear_birth_extension(old_layers, beta: int, rho: int | None, tail: int) -> dict:
    old = tuple(old_layers)
    require(old and all(type(x) is int for x in old) and
            type(beta) is int and type(tail) is int, (old, beta, tail))
    m = len(old)
    if m == 1:
        require(rho is None, rho)
        layers = (old[0] + beta, tail)
    else:
        require(type(rho) is int, rho)
        layers = tuple(old[x] + beta - x * rho for x in range(m)) + (tail,)
    old_seconds = second_differences(old)
    new_seconds = second_differences(layers)
    require(new_seconds[:len(old_seconds)] == old_seconds, (old, layers))
    require(len(new_seconds) == len(old_seconds) + (1 if m >= 2 else 0), (old, layers))
    return {"layers": layers, "beta": beta, "rho": rho, "tail": tail,
            "new_curvature": new_seconds[-1] if m >= 2 else None}


def extend_table(age: int, table: dict, beta: int, rho: int | None, tail: int) -> dict:
    m = validate_table(age, table)
    old = layers_at(age, m - 1, table)
    extension = shear_birth_extension(old, beta, rho, tail)
    A, B, D = (list(table[name]) for name in ("A", "B", "D"))
    B.append(B[-1] + 1 - beta)
    if m == 1:
        A.append(A[0])
        layers = extension["layers"]
        D.append(1 - (layers[1] - layers[0]) - (A[1] - A[0]))
    else:
        D.append(D[-1] + rho)
        A.append(2 * A[-1] - A[-2] - extension["new_curvature"])
    result = {"A": tuple(A), "B": tuple(B), "D": tuple(D)}
    require(layers_at(age, m, result) == list(extension["layers"]), (age, result, extension))
    for z in range(m):
        require(layers_at(age, z, result) == layers_at(age, z, table), (age, z))
    return result


def singleton_table(age: int, layer: int) -> dict:
    table = {"A": (0,), "B": (2 * anchor(age) + 1 - layer,), "D": (0,)}
    require(layers_at(age, 0, table) == [layer], (age, layer, table))
    return table


def singleton_candidate(layer: int) -> dict:
    return {"layers": (layer,), "beta": None, "rho": None, "tail": layer,
            "new_curvature": None, "newborn": True}


def options_for_previous(old_layers, residual: Counter[int]) -> list[dict]:
    old = tuple(old_layers)
    validate_residual(residual)
    support = sorted(residual)
    m = len(old)
    options = {}
    if m == 1:
        for first in support:
            for tail in support:
                candidate = shear_birth_extension(old, first - old[0], None, tail)
                counts = Counter(candidate["layers"])
                if all(counts[k] <= residual[k] for k in counts):
                    options[candidate["layers"]] = candidate
    else:
        for first in support:
            beta = first - old[0]
            for second in support:
                rho = beta - (second - old[1])
                prefix = tuple(old[x] + beta - x * rho for x in range(m))
                if prefix[:2] != (first, second) or any(x not in residual for x in prefix):
                    continue
                for tail in support:
                    candidate = shear_birth_extension(old, beta, rho, tail)
                    require(candidate["layers"][:m] == prefix, candidate)
                    counts = Counter(candidate["layers"])
                    if all(counts[k] <= residual[k] for k in counts):
                        options[candidate["layers"]] = candidate
    return [options[layers] for layers in sorted(options)]


def options_at_next_order(n: int, previous: dict,
                          residual: Counter[int]) -> dict[int, list[dict]]:
    validate_completion(n, previous)
    validate_residual(residual, total_capacity(n + 1))
    result = {}
    for age in active_ages(n + 1):
        if age in previous:
            table = previous[age]
            old = layers_at(age, len(table["A"]) - 1, table)
            result[age] = [{**c, "newborn": False} for c in options_for_previous(old, residual)]
        else:
            require(age == newborn_age(n + 1) and cohort_length(n + 1, age) == 1, (n, age))
            result[age] = [singleton_candidate(layer) for layer in sorted(residual)]
    return result


def solution_key(solution: tuple[dict, ...]) -> tuple:
    return tuple(c["layers"] for c in solution)


def enumerate_extensions(options: dict[int, list[dict]], residual: Counter[int]) -> list[tuple]:
    ages = sorted(options)
    require(options and set(ages) == set(range(len(ages))), ages)
    solutions = []
    def visit(index: int, remaining: Counter, chosen: list) -> None:
        if index == len(ages):
            if all(remaining[k] == 0 for k in residual):
                solutions.append(tuple(chosen))
            return
        for candidate in options[ages[index]]:
            counts = Counter(candidate["layers"])
            if any(counts[k] > remaining[k] for k in counts):
                continue
            nxt = Counter(remaining); nxt.subtract(counts)
            chosen.append(candidate); visit(index + 1, nxt, chosen); chosen.pop()
    visit(0, Counter(residual), [])
    return solutions


def independent_cartesian_count(options: dict[int, list[dict]], residual: Counter[int]) -> int:
    count = 0
    for chosen in itertools.product(*(options[age] for age in sorted(options))):
        combined = Counter()
        for candidate in chosen:
            combined.update(candidate["layers"])
        if combined == residual:
            count += 1
    return count


def restore_next_completion(n: int, previous: dict, solution: tuple) -> dict:
    ages = list(active_ages(n + 1)); require(len(solution) == len(ages), solution)
    result = {}
    for age, candidate in zip(ages, solution):
        if age in previous:
            require(candidate["newborn"] is False, candidate)
            result[age] = extend_table(age, previous[age], candidate["beta"],
                                       candidate["rho"], candidate["tail"])
        else:
            require(candidate["newborn"] is True and age == newborn_age(n + 1), candidate)
            result[age] = singleton_table(age, candidate["tail"])
    validate_completion(n + 1, result)
    for age in previous:
        for name in ("A", "B", "D"):
            require(result[age][name][:len(previous[age][name])] == previous[age][name], age)
    return result


def plain_candidate(candidate: dict) -> dict:
    return {"layers": list(candidate["layers"]), "beta": candidate["beta"],
            "rho": candidate["rho"], "tail": candidate["tail"],
            "new_curvature": candidate["new_curvature"], "newborn": candidate["newborn"],
            "multiplicities": integer_items(Counter(candidate["layers"]))}


def plain_completion(completion: dict) -> dict:
    return {str(age): {name: list(values) for name, values in table.items()}
            for age, table in sorted(completion.items())}


def tables_from_signature(age: int, signature: dict) -> dict:
    max_z = len(signature["u"]) - 1
    require(max_z >= 0 and len(signature["w"]) == max_z and
            len(signature["c"]) == max(0, max_z - 1), signature)
    A = [0]
    if max_z:
        A.append(0)
    for x in range(1, max_z):
        A.append(2 * A[x] - A[x - 1] - signature["c"][x - 1])
    B = [2 * anchor(age) + 1 + z - signature["u"][z] for z in range(max_z + 1)]
    D = [0] + [1 - signature["w"][z - 1] for z in range(1, max_z + 1)]
    table = {"A": tuple(A), "B": tuple(B), "D": tuple(D)}
    for z in range(max_z + 1):
        expected = [signature["u"][z]] if z == 0 else None
        if z:
            expected = [signature["u"][z], signature["u"][z] + signature["w"][z - 1]]
            for x in range(1, z):
                expected.append(2 * expected[x] - expected[x - 1] + signature["c"][x - 1])
        require(layers_at(age, z, table) == expected, (age, z, table, expected))
    return table


def synthetic_signatures() -> dict:
    return {
        0: {"u": (2,) * 6, "w": (0,) * 5, "c": (0,) * 4},
        1: {"u": (3,) * 5, "w": (0,) * 4, "c": (0,) * 3},
        2: {"u": (5,) * 4, "w": (1,) * 3, "c": (-2, -2)},
        3: {"u": (7, 7), "w": (0,), "c": ()},
    }


def previous_round132() -> dict:
    return {
        0: {"A": (0, 0, 0, 0, 0), "B": (2, 2, 2, 2, 2), "D": (0, 0, 0, 0, 0)},
        1: {"A": (0, 1, 1, 1), "B": (1, 1, -1, -1), "D": (0, 0, 1, 0)},
        2: {"A": (0, 0, 2), "B": (-1, -1, 0), "D": (0, 0, -1)},
        3: {"A": (0,), "B": (-3,), "D": (0,)},
    }


def explicit_residuals() -> dict[int, Counter]:
    return {
        4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
        8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
        9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
    }


def birth_certificate() -> dict:
    transitions = births = 0; birth_rows = []
    for n in range(4, FORMULA_MAX_ORDER):
        old, new = active_ages(n), active_ages(n + 1)
        added = set(new) - set(old)
        require(set(old) <= set(new) and len(added) <= 1, (n, old, new))
        for age in old:
            require(cohort_length(n + 1, age) == cohort_length(n, age) + 1, (n, age))
        baby = newborn_age(n + 1)
        require((baby is not None) == bool(added) and (baby is None or added == {baby}), n)
        if baby is not None:
            births += 1; birth_rows.append({"order": n + 1, "age": baby})
            require(cohort_length(n + 1, baby) == 1, baby)
        transitions += 1
    require((transitions, births) == (56, 29), (transitions, births))
    require(active_ages(10) == (0, 1, 2, 3, 4) and newborn_age(10) == 4 and
            newborn_age(9) is None, "birth boundary")
    return {"orders": [4, FORMULA_MAX_ORDER], "transitions_checked": transitions,
            "new_cohort_births_checked": births, "birth_rows": birth_rows,
            "at_most_one_new_cohort_per_order": True,
            "new_cohort_is_exactly_a_one_point_cohort": True,
            "old_cohort_lengths_increase_by_exactly_one": True, "saved_target_read": False}


def synthetic_newborn_certificate() -> dict:
    signatures = synthetic_signatures()
    previous = {age: tables_from_signature(age, signature)
                for age, signature in signatures.items()}
    validate_completion(9, previous)
    old_layers = {age: layers_at(age, len(table["A"]) - 1, table)
                  for age, table in previous.items()}
    require(old_layers == {0: [2] * 6, 1: [3] * 5, 2: [5, 6, 5, 2], 3: [7, 7]}, old_layers)
    parameters = {0: {"beta": 0, "rho": 0, "tail": 2},
                  1: {"beta": 0, "rho": 0, "tail": 3},
                  2: {"beta": 0, "rho": 0, "tail": 5},
                  3: {"beta": 0, "rho": 0, "tail": 7}}
    prescribed_old = {age: extend_table(age, previous[age], parameters[age]["beta"],
                                        parameters[age]["rho"], parameters[age]["tail"])
                      for age in range(4)}
    prescribed_layers = {age: layers_at(age, len(table["A"]) - 1, table)
                         for age, table in prescribed_old.items()}
    singleton_table(4, 2); prescribed_layers[4] = [2]
    require(prescribed_layers == {0: [2] * 7, 1: [3] * 6, 2: [5, 6, 5, 2, 5],
                                  3: [7, 7, 7], 4: [2]}, prescribed_layers)
    residual = Counter(itertools.chain.from_iterable(prescribed_layers.values()))
    require(residual == Counter({2: 9, 3: 6, 5: 3, 6: 1, 7: 3}) and
            sum(residual.values()) == total_capacity(10) == 22, residual)
    options = options_at_next_order(9, previous, residual)
    counts = {age: len(options[age]) for age in sorted(options)}
    require(counts == {0: 9, 1: 10, 2: 18, 3: 112, 4: 5}, counts)
    product_size = math.prod(counts.values()); require(product_size == 907200, product_size)
    solutions = enumerate_extensions(options, residual)
    full_count = independent_cartesian_count(options, residual)
    require(len(solutions) == full_count == 2170, (len(solutions), full_count))
    key = tuple(tuple(prescribed_layers[age]) for age in range(5))
    prescribed = [s for s in solutions if solution_key(s) == key]
    require(len(prescribed) == 1, len(prescribed))
    restored = restore_next_completion(9, previous, prescribed[0])
    require({age: layers_at(age, len(table["A"]) - 1, table)
             for age, table in restored.items()} == prescribed_layers, restored)
    newborn_census = Counter(s[4]["tail"] for s in solutions)
    require(set(newborn_census) == {2, 3, 5, 6, 7} and
            sum(newborn_census.values()) == len(solutions), newborn_census)
    return {
        "description": "arbitrary order-nine signatures and a synthetic order-ten residual",
        "old_order": 9, "new_order": 10, "newborn_age": 4,
        "signatures": {str(age): {key: list(values) for key, values in signature.items()}
                       for age, signature in signatures.items()},
        "old_layers": {str(age): layers for age, layers in old_layers.items()},
        "prescribed_parameters": {str(age): params for age, params in parameters.items()},
        "prescribed_new_layers": {str(age): layers for age, layers in prescribed_layers.items()},
        "synthetic_residual": integer_items(residual), "residual_total": sum(residual.values()),
        "candidate_counts_by_age": {str(age): count for age, count in counts.items()},
        "candidate_census": {str(age): [plain_candidate(c) for c in options[age]]
                             for age in sorted(options)},
        "cartesian_product_size": product_size,
        "recursive_exact_completion_count": len(solutions),
        "independent_full_cartesian_exact_completion_count": full_count,
        "prescribed_completion_occurrences": len(prescribed),
        "restored_prescribed_A_B_D": plain_completion(restored),
        "newborn_layer_value_census": integer_items(newborn_census),
        "all_five_residual_support_values_occur_as_the_newborn_in_some_completion": True,
        "exact_residual_identifies_the_newborn_layer": False,
        "exact_residual_identifies_a_unique_joint_extension": False,
        "residual_is_synthetic_not_a_saved_target_prediction": True, "saved_target_read": False,
    }


def build_analysis() -> dict:
    births = birth_certificate(); example = synthetic_newborn_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-newborn-support-extension-round134-v1",
            "round": 134, "date": "2026-12-04", "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "binary_assignment_variables_used": False, "artificial_coefficient_bound_used": False,
            "arbitrary_order_finite_support_extension_proved": True,
            "newborn_singleton_included_in_the_same_support_rule": True,
            "recursive_exact_merge_is_sound_and_complete": True,
            "finite_saved_target_audit_in_main_witness": False,
            "order10_saved_target_completion_constructed": False,
            "order10_saved_target_success_or_failure_claimed": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False, "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False, "C002_proved": False,
            "Z_n_equals_one_proved": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "input": "any order-n completion and any finite residual multiset of size N_(n+1)",
            "old_multi_point": "p,q,t in supp(R); beta=p-k0 and rho=beta-(q-k1)",
            "old_single_point": "p,t in supp(R); beta=p-k0 and rho is absent",
            "newborn": "its one point t ranges over supp(R)",
            "candidate_filter": "Counter(new layers) <= R componentwise",
            "candidate_upper_bounds": "s^3 for old multi-point, s^2 for old one-point, s for newborn",
            "global_characterization": "sum_a Counter(K_a^+) = R over the ordered Cartesian product",
            "recursive_subtraction_preserves_exactly_all_global_completions": True,
            "no_artificial_bound_on_parameters_or_curvature": True,
            "restoration_preserves_every_old_table_entry": True,
            "newborn_canonical_gauge": "A(0)=D(0)=0, B(0)=2r+1-t",
            "finite_enumeration_is_not_an_arbitrary_order_target_completion": True,
            "actual_target_assignment_follows": False,
        },
        "birth_certificate": births, "synthetic_newborn_example": example,
        "summary": {
            "birth_transitions_checked": births["transitions_checked"],
            "new_cohort_births_checked": births["new_cohort_births_checked"],
            "synthetic_old_order": 9, "synthetic_new_order": 10, "synthetic_newborn_age": 4,
            "synthetic_residual_total": example["residual_total"],
            "synthetic_candidate_counts": example["candidate_counts_by_age"],
            "synthetic_cartesian_candidates_checked": example["cartesian_product_size"],
            "synthetic_exact_completions": example["recursive_exact_completion_count"],
            "recursive_and_full_cartesian_counts_agree": True,
            "newborn_values_in_some_synthetic_completion": [2, 3, 5, 6, 7],
            "saved_target_read": False, "order10_saved_target_completion_constructed": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
    }


def build_saved_target_audit() -> dict:
    orders = list(range(1, 10)); residuals = explicit_residuals()
    previous = previous_round132(); validate_completion(8, previous)
    target9 = residuals[9]; options = options_at_next_order(8, previous, target9)
    counts = {age: len(options[age]) for age in sorted(options)}
    require(counts == {0: 14, 1: 27, 2: 66, 3: 34}, counts)
    product_size = math.prod(counts.values()); require(product_size == 848232, product_size)
    solutions = enumerate_extensions(options, target9)
    full_count = independent_cartesian_count(options, target9)
    require(len(solutions) == full_count == 940, (len(solutions), full_count))
    triples = sorted({tuple(s[age]["new_curvature"] for age in range(3)) for s in solutions})
    require(len(triples) == 417, len(triples))
    canonical_solution = min(solutions, key=solution_key)
    expected = ((10, 11, 12, 13, 14, 8), (11, 11, 12, 13, 8),
                (8, 11, 12, 11), (11, 12))
    require(solution_key(canonical_solution) == expected, canonical_solution)
    canonical = restore_next_completion(8, previous, canonical_solution)
    require({age: layers_at(age, len(table["A"]) - 1, table)
             for age, table in canonical.items()} ==
            {age: list(layers) for age, layers in enumerate(expected)}, canonical)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-newborn-support-extension-finite-audit-round134-v1",
            "round": 134, "date": "2026-12-04", "target_file_read": True,
            "used_in_main_construction": False, "solver_used": False,
            "binary_assignment_variables_used": False, "artificial_coefficient_bound_used": False,
            "saved_target_orders_available": [1, 9], "saved_residual_orders_available": [4, 9],
            "order10_saved_residual_available": False,
            "missing_order10_target_is_not_a_mathematical_obstruction": True,
            "order10_saved_target_success_or_failure_claimed": False,
            "general_engine_reproduces_round133_order9_counts": True,
            "round132_table_preserved_as_a_strict_prefix": True,
            "all_848232_cartesian_candidates_checked_without_pruning": True,
            "recursive_and_full_cartesian_counts_agree": True,
            "independent_replay_recomputes_target_provenance": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "minimum_failure_order_determined": False, "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False, "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False, "original_problem_solved": False,
        },
        "saved_target_orders": orders,
        "residual_layers": {str(n): integer_items(residuals[n]) for n in sorted(residuals)},
        "finite_problem": {
            "old_order": 8, "new_order": 9, "newborn_age": None, "ordered_ages": [0, 1, 2, 3],
            "scope": "only extensions preserving the complete round-132 order-eight table",
            "same_general_engine_as_the_target_free_newborn_example": True,
            "not_a_count_of_the_whole_vertical_curvature_class": True,
        },
        "candidate_counts_by_age": {str(age): count for age, count in counts.items()},
        "candidate_census": {str(age): [plain_candidate(c) for c in options[age]]
                             for age in sorted(options)},
        "cartesian_product_size": product_size, "recursive_exact_completion_count": len(solutions),
        "independent_full_cartesian_exact_completion_count": full_count,
        "distinct_new_birth_curvature_triple_count": len(triples),
        "distinct_new_birth_curvature_triples": [list(values) for values in triples],
        "canonical_completion": {
            "solution": [plain_candidate(c) for c in canonical_solution],
            "explicit_A_B_D": plain_completion(canonical),
            "order9_layers": {str(age): list(layers) for age, layers in enumerate(expected)},
        },
        "order10_missing_from_saved_targets": True,
        "order10_enumeration_not_performed_against_a_nonexistent_saved_residual": True,
        "actual_target_assignment_follows": False, "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def exhaustive_small_support_crosscheck() -> dict:
    checked = 0
    for m in (1, 2, 3):
        for old in itertools.product((-1, 0, 1), repeat=m):
            for beta in range(-2, 3):
                rhos = (None,) if m == 1 else range(-2, 3)
                for rho in rhos:
                    for tail in range(-2, 3):
                        expected = shear_birth_extension(old, beta, rho, tail)
                        residual = Counter(expected["layers"])
                        options = options_for_previous(old, residual)
                        matches = [c for c in options if c["layers"] == expected["layers"]]
                        require(len(matches) == 1 and
                                all(matches[0][key] == expected[key]
                                    for key in ("beta", "rho", "tail", "new_curvature")),
                                (old, expected, matches))
                        checked += 1
    require(checked == 4575, checked)
    return {"old_cohorts_checked": 39, "prescribed_extensions_recovered": checked,
            "old_lengths": [1, 3], "coefficient_range_used_only_for_finite_test": [-2, 2],
            "test_bounds_are_not_bounds_in_the_general_theorem": True}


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
            "saved_target_orders": list(range(1, 10)),
            "order10_saved_residual_available": False,
            "missing_order10_target_is_not_a_mathematical_obstruction": True,
            "small_support_crosscheck": exhaustive_small_support_crosscheck(),
            "project_module_imported": False, "target_file_read": False,
            "saved_target_provenance_independently_recomputed": False,
            "solver_used": False, "writes_files": False,
            "synthetic_order10_example_is_not_a_saved_target_prediction": True,
            "order10_saved_target_success_or_failure_claimed": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        }
        print(json.dumps(output, ensure_ascii=False, indent=2, sort_keys=True))
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc


if __name__ == "__main__":
    main()
