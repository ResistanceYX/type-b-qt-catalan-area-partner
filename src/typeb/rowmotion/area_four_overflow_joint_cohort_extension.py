#!/usr/bin/env python3
"""Round 133: joint affine shears, tail births and cohort capacities.

For an old cohort (k_0,...,k_(z-1)), the next frozen-curvature cohort is
exactly k_x^+=k_x+beta-x*rho on the old prefix, with one freely appended
tail k_z^+=t.  Old second differences survive unchanged and exactly one new
curvature is born when z>=2.  Different ages extend independently.

The main construction is target-free.  A strictly isolated audit preserves
round 132's order-eight table and exhaustively extends it through order nine.
Neither the finite audit nor a selected completion identifies the saved
target's actual assignment, a natural statistic, or the original problem.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_frozen_cohort_curvature as afc
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_vertical_curvature as aov

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合cohort延拓.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合cohort延拓有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 9
Table = dict[str, tuple[int, ...]]
Completion = dict[int, Table]
Candidate = dict[str, object]


class VerificationError(ValueError):
    """A joint-extension, capacity, finite audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_age(age: int) -> None:
    require(type(age) is int and age >= 0, age)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def second_differences(values: list[int] | tuple[int, ...]) -> list[int]:
    return [values[x + 1] - 2 * values[x] + values[x - 1]
            for x in range(1, len(values) - 1)]


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def validate_layers(layers: list[int] | tuple[int, ...]) -> tuple[int, ...]:
    require(type(layers) in (list, tuple) and len(layers) >= 1 and
            all(type(value) is int for value in layers), layers)
    return tuple(layers)


def validate_table(age: int, tables: Table) -> int:
    validate_age(age)
    require(type(tables) is dict and set(tables) == {"A", "B", "D"}, tables)
    lengths = {name: len(values) for name, values in tables.items()}
    require(len(set(lengths.values())) == 1 and lengths["A"] >= 1, lengths)
    for values in tables.values():
        require(type(values) is tuple and
                all(type(value) is int for value in values), tables)
    require(tables["D"][0] == 0, ("D(0) must be normalized", tables))
    return len(tables["A"])


def table_as_dicts(tables: Table) -> dict[str, dict[int, int]]:
    return {name: dict(enumerate(values)) for name, values in tables.items()}


def table_from_dicts(tables: dict[str, dict[int, int]]) -> Table:
    require(set(tables) == {"A", "B", "D"}, tables)
    return {name: tuple(values[index] for index in range(len(values)))
            for name, values in tables.items()}


def demo_table(age: int, max_z: int) -> Table:
    validate_age(age)
    require(type(max_z) is int and max_z >= 0, max_z)
    return {"A": tuple(aov.demo_A(x, age) for x in range(max_z + 1)),
            "B": tuple(aov.demo_B(z, age) for z in range(max_z + 1)),
            "D": tuple(aov.demo_D(z, age) for z in range(max_z + 1))}


def layers_at(age: int, z: int, tables: Table) -> list[int]:
    length = validate_table(age, tables)
    require(type(z) is int and 0 <= z < length, (age, z, length))
    r = aov.anchor(age)
    return [2 * r + 1 + x + z - tables["A"][x] - tables["B"][z] -
            x * tables["D"][z] for x in range(z + 1)]


def shear_birth_extension(old_layers: list[int] | tuple[int, ...], beta: int,
                          rho: int | None, tail: int) -> Candidate:
    """Extend one cohort; rho is absent exactly for a one-point old cohort."""
    old = validate_layers(old_layers)
    require(type(beta) is int and type(tail) is int, (beta, tail))
    m = len(old)
    if m == 1:
        require(rho is None, ("rho is not defined for z=1", rho))
        layers = (old[0] + beta, tail)
    else:
        require(type(rho) is int, rho)
        layers = tuple(old[x] + beta - x * rho for x in range(m)) + (tail,)
    old_seconds = second_differences(old)
    new_seconds = second_differences(layers)
    require(new_seconds[:len(old_seconds)] == old_seconds,
            (old, layers, old_seconds, new_seconds))
    require(len(new_seconds) == len(old_seconds) + (1 if m >= 2 else 0),
            (old, layers, new_seconds))
    return {"layers": layers, "beta": beta, "rho": rho, "tail": tail,
            "new_curvature": new_seconds[-1] if m >= 2 else None}


def extension_from_layers(old_layers: list[int] | tuple[int, ...],
                          new_layers: list[int] | tuple[int, ...]) -> Candidate:
    old = validate_layers(old_layers)
    new = validate_layers(new_layers)
    require(len(new) == len(old) + 1, (old, new))
    beta = new[0] - old[0]
    rho = None if len(old) == 1 else beta - (new[1] - old[1])
    extension = shear_birth_extension(old, beta, rho, new[-1])
    require(extension["layers"] == new, (old, new, extension))
    return extension


def extend_tables(age: int, tables: Table, beta: int, rho: int | None,
                  tail: int, newborn_A1: int | None = None) -> Table:
    """Append one z-column using the equivalent A,B,D update formulas."""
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
        require(type(new_layers) is tuple, extension)
        w1 = new_layers[1] - new_layers[0]
        D.append(1 - w1 - (A[1] - A[0]))
    else:
        require(type(rho) is int, rho)
        curvature = extension["new_curvature"]
        require(type(curvature) is int, extension)
        D.append(D[-1] + rho)
        A.append(2 * A[-1] - A[-2] - curvature)
    result = {"A": tuple(A), "B": tuple(B), "D": tuple(D)}
    require(validate_table(age, result) == m + 1, result)
    require(layers_at(age, m, result) == list(extension["layers"]),
            (age, tables, extension, result))
    for z in range(m):
        require(layers_at(age, z, result) == layers_at(age, z, tables),
                (age, z, "old table values changed"))
    return result


def joint_extension(previous: Completion, parameters: dict[int, dict]) -> Completion:
    """Different ages are extended independently; no global target is read."""
    require(type(previous) is dict and previous and
            set(previous) == set(parameters), (previous, parameters))
    result = {}
    for age in sorted(previous):
        table = previous[age]
        params = parameters[age]
        require(set(params) <= {"beta", "rho", "tail", "newborn_A1"} and
                {"beta", "rho", "tail"} <= set(params), params)
        result[age] = extend_tables(age, table, params["beta"], params["rho"],
                                    params["tail"], params.get("newborn_A1"))
    return result


def birth_order(age: int) -> int:
    validate_age(age)
    return age + aov.anchor(age) + 2


def cohort_length(n: int, age: int) -> int:
    validate_order(n)
    validate_age(age)
    return max(0, n - birth_order(age) + 1)


def active_cohort_count(n: int) -> int:
    validate_order(n)
    return sum(birth_order(age) <= n for age in range(n + 1))


def total_capacity(n: int) -> int:
    validate_order(n)
    return sum(cohort_length(n, age) for age in range(n + 1))


def capacity_recurrence(n: int) -> dict[str, int]:
    """N_(n+1)=N_n+C_n+1 exactly when a new cohort is born at n+1."""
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
    """A completely prescribed three-age example, independent of demo functions."""
    signatures = {
        0: {"u": (3, 4, 5), "w": (1, 0), "c": (2,)},
        1: {"u": (4, 2), "w": (-1,), "c": ()},
        2: {"u": (6,), "w": (), "c": ()},
    }
    before = {age: table_from_dicts(afc.tables_from_signature(age, signature))
              for age, signature in signatures.items()}
    parameters = {
        0: {"beta": 2, "rho": -1, "tail": 17},
        1: {"beta": -3, "rho": 2, "tail": 4},
        2: {"beta": 5, "rho": None, "tail": -2},
    }
    after = joint_extension(before, parameters)
    extensions = {}
    for age in sorted(before):
        old = layers_at(age, len(before[age]["A"]) - 1, before[age])
        new = layers_at(age, len(after[age]["A"]) - 1, after[age])
        extension = extension_from_layers(old, new)
        require({key: extension[key] for key in ("beta", "rho", "tail")} ==
                parameters[age], (age, extension, parameters[age]))
        require(new[:len(old)] == [old[x] + parameters[age]["beta"] -
                                   x * (parameters[age]["rho"] or 0)
                                   for x in range(len(old))], (age, old, new))
        require(second_differences(new)[:len(second_differences(old))] ==
                second_differences(old), (age, old, new))
        for name in ("A", "B", "D"):
            require(after[age][name][:len(before[age][name])] == before[age][name],
                    (age, name, "strict table prefix changed"))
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
    formula_counts = []
    direct_counts = []
    recurrence_rows = []
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = aors.overflow_records(n)
        groups: dict[int, list[dict]] = defaultdict(list)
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
            require(coordinates == aov.cohort_coordinates(n, age), (n, age))
            require(len(group) == cohort_length(n, age), (n, age))
            z = len(group) - 1
            layers = aov.cohort_layers_z(age, z)
            require(layers == layers_at(age, z, demo_table(age, z)), (n, age))
            positions += len(layers)
            cohorts += 1
            if z == 0:
                continue
            previous = aov.cohort_layers_z(age, z - 1)
            old_tables = demo_table(age, z - 1)
            new_tables = demo_table(age, z)
            beta = 1 + aov.demo_B(z - 1, age) - aov.demo_B(z, age)
            rho = aov.demo_D(z, age) - aov.demo_D(z - 1, age) if z >= 2 else None
            extension = shear_birth_extension(previous, beta, rho, layers[-1])
            require(extension["layers"] == tuple(layers), (n, age, extension, layers))
            updated = extend_tables(age, old_tables, beta, rho, layers[-1],
                                    aov.demo_A(1, age) if z == 1 else None)
            require(updated == new_tables, (n, age, updated, new_tables))
            old_seconds = second_differences(previous)
            new_seconds = second_differences(layers)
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
        direct = aors.overflow_records(n, direct=True)
        formula = aors.overflow_records(n)
        require([(row["pair_i"], row["pair_j"], row["age"]) for row in direct] ==
                [(row["pair_i"], row["pair_j"], row["age"]) for row in formula], n)
        require(all(research.area(row["path_word"]) == 4 for row in direct), n)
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
    """Build only target-free arbitrary-order theorems and finite replay."""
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


def options_for_previous(old_layers: list[int] | tuple[int, ...],
                         residual: Counter[int]) -> list[Candidate]:
    """Exhaust every extension whose layer multiset is contained in residual.

    Exact global matching forces every new layer into the finite residual
    support.  Thus p,q,t range over that support; no coefficient bound is used.
    """
    old = validate_layers(old_layers)
    validate_residual(residual)
    support = sorted(residual)
    m = len(old)
    options: dict[tuple[int, ...], Candidate] = {}
    if m == 1:
        for first in support:
            beta = first - old[0]
            for tail in support:
                candidate = shear_birth_extension(old, beta, None, tail)
                layers = candidate["layers"]
                require(type(layers) is tuple, candidate)
                counts = Counter(layers)
                if all(counts[layer] <= residual[layer] for layer in counts):
                    options[layers] = candidate
    else:
        for first in support:
            beta = first - old[0]
            for second in support:
                rho = beta - (second - old[1])
                prefix = tuple(old[x] + beta - x * rho for x in range(m))
                if prefix[0] != first or prefix[1] != second or any(
                        value not in residual for value in prefix):
                    continue
                for tail in support:
                    candidate = shear_birth_extension(old, beta, rho, tail)
                    layers = candidate["layers"]
                    require(type(layers) is tuple and layers[:m] == prefix, candidate)
                    counts = Counter(layers)
                    if all(counts[layer] <= residual[layer] for layer in counts):
                        options[layers] = candidate
    return [options[layers] for layers in sorted(options)]


def enumerate_joint_completions(options: dict[int, list[Candidate]],
                                residual: Counter[int]) -> list[tuple[Candidate, ...]]:
    """Recursive exact-multiset merge; returns every ordered age completion."""
    require(type(options) is dict and set(options) == {0, 1, 2, 3}, options)
    validate_residual(residual)
    ages = sorted(options)
    solutions: list[tuple[Candidate, ...]] = []

    def visit(index: int, remaining: Counter[int], chosen: list[Candidate]) -> None:
        if index == len(ages):
            if all(remaining[layer] == 0 for layer in residual):
                solutions.append(tuple(chosen))
            return
        for candidate in options[ages[index]]:
            layers = candidate["layers"]
            require(type(layers) is tuple, candidate)
            counts = Counter(layers)
            if any(counts[layer] > remaining[layer] for layer in counts):
                continue
            next_remaining = Counter(remaining)
            next_remaining.subtract(counts)
            chosen.append(candidate)
            visit(index + 1, next_remaining, chosen)
            chosen.pop()

    visit(0, Counter(residual), [])
    return solutions


def independent_cartesian_count(options: dict[int, list[Candidate]],
                                residual: Counter[int]) -> int:
    """No recursive pruning: inspect the complete fourfold Cartesian product."""
    ages = sorted(options)
    count = 0
    for chosen in itertools.product(*(options[age] for age in ages)):
        combined: Counter[int] = Counter()
        for candidate in chosen:
            layers = candidate["layers"]
            require(type(layers) is tuple, candidate)
            combined.update(layers)
        if combined == residual:
            count += 1
    return count


def solution_key(solution: tuple[Candidate, ...]) -> tuple[tuple[int, ...], ...]:
    return tuple(candidate["layers"] for candidate in solution)


def curvature_triple(solution: tuple[Candidate, ...]) -> tuple[int, int, int]:
    require(len(solution) == 4, solution)
    values = tuple(solution[age]["new_curvature"] for age in range(3))
    require(all(type(value) is int for value in values), values)
    return values


def restore_completion(previous: Completion,
                       solution: tuple[Candidate, ...]) -> Completion:
    require(set(previous) == {0, 1, 2, 3} and len(solution) == 4, previous)
    result = {}
    for age in range(4):
        candidate = solution[age]
        result[age] = extend_tables(age, previous[age], candidate["beta"],
                                    candidate["rho"], candidate["tail"])
    return result


def plain_candidate(candidate: Candidate) -> dict:
    return {"layers": list(candidate["layers"]), "beta": candidate["beta"],
            "rho": candidate["rho"], "tail": candidate["tail"],
            "new_curvature": candidate["new_curvature"],
            "multiplicities": integer_items(Counter(candidate["layers"]))}


def plain_completion(completion: Completion) -> dict:
    return {str(age): {name: list(values) for name, values in tables.items()}
            for age, tables in sorted(completion.items())}


def validate_audit_completion(completion: Completion) -> None:
    require(set(completion) == {0, 1, 2, 3}, completion)
    expected_lengths = {0: 6, 1: 5, 2: 4, 3: 2}
    previous = afc.explicit_frozen_completion()
    for age, tables in completion.items():
        require(validate_table(age, tables) == expected_lengths[age], (age, tables))
        for name in ("A", "B", "D"):
            require(tables[name][:len(previous[age][name])] == previous[age][name],
                    (age, name, "round-132 strict prefix changed"))
        require(tables["A"][0] == 0 and tables["D"][0] == 0, (age, tables))
        if age == 3:
            require(tables["A"][1] == tables["A"][0],
                    (age, "newborn canonical first-step gauge", tables))


def order_nine_layers(completion: Completion) -> dict[str, list[int]]:
    result = {}
    for age, tables in completion.items():
        z = len(tables["A"]) - 1
        require(birth_order(age) + z == 9, (age, z))
        result[str(age)] = layers_at(age, z, tables)
    return result


def saved_residuals(target_path: str | Path = DEFAULT_TARGETS) -> dict[int, Counter[int]]:
    """The only function in this module that reads saved-target coefficients."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = aojr.saved_target_audit(path)
    residual = {int(n): Counter({layer: multiplicity for layer, multiplicity in rows})
                for n, rows in previous["residual_layers"].items()
                if 4 <= int(n) <= AUDIT_MAX_ORDER}
    expected = {
        4: Counter({3: 1}),
        5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
        8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
        9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
    }
    require(residual == expected, residual)
    return residual


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Exhaustive order-nine saved-target audit; never called by build_analysis."""
    residual = saved_residuals(target_path)
    target9 = residual[9]
    previous = afc.explicit_frozen_completion()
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

    assignments = {n: afc.audit_assignment_rows(n, canonical) for n in range(4, 10)}
    alternative_assignments = {n: afc.audit_assignment_rows(n, alternative)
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


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def verify_audit_witness(path: str | Path = DEFAULT_AUDIT_WITNESS,
                         target_path: str | Path = DEFAULT_TARGETS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_saved_target_audit(target_path)
    require(raw == rebuilt, "saved audit witness differs from deterministic reconstruction")
    return {"finite_completions_at_order9": 940,
            "distinct_birth_curvature_triples": 417,
            "cartesian_candidates_checked": 848232,
            "paths_per_selected_completion": 49,
            "order9_path_count": 17,
            "original_problem_solved": rebuilt["metadata"]["original_problem_solved"]}


def write_new(result: dict, output: Path) -> None:
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()},
                     ensure_ascii=False, indent=2))


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output")
    action.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    action.add_argument("--audit-output")
    action.add_argument("--verify-audit", nargs="?", const=str(DEFAULT_AUDIT_WITNESS))
    action.add_argument("--target-audit", nargs="?", const=str(DEFAULT_TARGETS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    elif args.verify_audit is not None:
        print(json.dumps(verify_audit_witness(args.verify_audit), ensure_ascii=False, indent=2))
    elif args.target_audit is not None:
        print(json.dumps(build_saved_target_audit(args.target_audit), ensure_ascii=False, indent=2))
    elif args.audit_output:
        write_new(build_saved_target_audit(), Path(args.audit_output))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
