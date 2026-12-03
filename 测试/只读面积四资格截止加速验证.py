#!/usr/bin/env python3
"""Standard-library-only independent replay of the Round-114 witness.

No project module is imported, no saved target is read, and no file is written.
The verifier independently enumerates area-three targets, reconstructs the
oldest-first schedule and both swaps, checks every cohort deadline, replays all
target and permutation certificates, and compares the full JSON byte for byte.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四资格截止加速.json"
EXPECTED_HASH = "0f90196329e4d989e2cf8a6e3343c0b1f63376ed217820b166c94c4593848c27"
Base = tuple[str, int, int | None, int | None]
Partition = tuple[int, ...]
MAX_COHORT = 50
DIRECT_MAX_ORDER = 12
STABLE_MAX_ORDER = 24
PERMUTATION_FORMULA_MAX_COHORT = 10
PERMUTATION_ENUMERATION_MAX_COHORT = 4


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ValueError(message)


def staircase(n: int) -> Partition:
    require(type(n) is int and n >= 1, n)
    return tuple(2 * n - 1 - 2 * row for row in range(n))


def strict(target: Partition) -> None:
    require(all(type(part) is int and part > 0 for part in target), target)
    require(all(target[index] > target[index + 1]
                for index in range(len(target) - 1)), target)


def from_losses(order: int, losses: list[int]) -> Partition:
    require(len(losses) == order and sum(losses) == 3, (order, losses))
    target = tuple(part - loss for part, loss in zip(staircase(order), losses)
                   if part - loss > 0)
    strict(target)
    require(sum(target) == order * order - 3, (order, losses, target))
    return target


def j1_partition(order: int) -> Partition:
    require(type(order) is int and order >= 2, order)
    return from_losses(order, [2, 1] + [0] * (order - 2))


def pair_partition(order: int, i: int, j: int) -> Partition:
    require(type(order) is int and order >= 3 and 2 <= i < j <= order,
            (order, i, j))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    return from_losses(order, losses)


def area_three_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return 0 if n == 1 else n - 1 + math.comb(n, 3)


@lru_cache(maxsize=None)
def area_three_records(n: int) -> tuple[dict, ...]:
    """Independent exhaustive three-loss enumeration with strictness filtering."""
    require(type(n) is int and n >= 1, n)
    if n == 1:
        return ()
    full = staircase(n)
    records = []

    def visit(row: int, remaining: int, parts: list[int], losses: list[int]) -> None:
        if row == n:
            if remaining:
                return
            target = tuple(part for part in parts if part)
            if any(target[index] <= target[index + 1]
                   for index in range(len(target) - 1)):
                return
            require(sum(target) == n * n - 3, (n, target))
            records.append({"partition": list(target), "row_losses": losses,
                            "tail_deficit": sum(losses[1:])})
            return
        original = full[row]
        for loss in range(min(3, remaining, original) + 1):
            part = original - loss
            if parts:
                previous = parts[-1]
                if previous == 0:
                    if part != 0:
                        continue
                elif previous <= part:
                    continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])

    visit(0, 3, [], [])
    records.sort(key=lambda row: tuple(row["partition"]), reverse=True)
    require(len(records) == area_three_count(n), (n, len(records)))
    require(len(records) == len({tuple(row["partition"]) for row in records}), n)
    return tuple(records)


def j1(order: int) -> Base:
    require(type(order) is int and order >= 2, order)
    return ("j1", order, None, None)


def pair(order: int, i: int, j: int) -> Base:
    require(type(order) is int and order >= 3 and type(i) is int and
            type(j) is int and 2 <= i < j <= order, (order, i, j))
    return ("pair", order, i, j)


def minimum_layer(base: Base) -> int:
    kind, order, _, _ = base
    if kind == "j1":
        require(order >= 2, base)
        return order - 1
    require(kind == "pair" and order >= 3, base)
    return order


def first_deep_order(base: Base) -> int:
    return minimum_layer(base) + 2


def base_record(base: Base) -> dict:
    kind, order, i, j = base
    if kind == "j1":
        require(type(order) is int and order >= 2 and i is None and j is None, base)
    else:
        require(kind == "pair" and type(order) is int and order >= 3 and
                type(i) is int and type(j) is int and 2 <= i < j <= order, base)
    return {"kind": kind, "base_order": order, "pair_i": i, "pair_j": j,
            "minimum_layer": minimum_layer(base),
            "first_deep_order": first_deep_order(base)}


def eligible_count(x: int) -> int:
    require(type(x) is int and x >= 1, x)
    return x + math.comb(x, 3)


def newborn_count(x: int) -> int:
    require(type(x) is int and x >= 1, x)
    return 1 + math.comb(x - 1, 2)


def cumulative_quota(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return math.comb(k, 2)


def newborn_bases(k: int) -> list[Base]:
    require(type(k) is int and k >= 1, k)
    rows: list[Base] = [j1(k + 1)]
    if k >= 3:
        rows.extend(pair(k, i, j) for i in range(2, k)
                    for j in range(i + 1, k + 1))
    require(len(rows) == newborn_count(k) and
            all(minimum_layer(base) == k for base in rows), k)
    return rows


def eligible_bases(k: int) -> list[Base]:
    require(type(k) is int and k >= 1, k)
    rows = [j1(order) for order in range(2, k + 2)]
    rows.extend(pair(order, i, j) for order in range(3, k + 1)
                for i in range(2, order) for j in range(i + 1, order + 1))
    require(len(rows) == eligible_count(k) and
            all(minimum_layer(base) <= k for base in rows), k)
    return rows


def backlog_count(k: int) -> int:
    require(type(k) is int and k >= 0, k)
    if k == 0:
        return 0
    value = eligible_count(k) - cumulative_quota(k)
    require(value == k * (k * k - 6 * k + 11) // 6 and value > 0, (k, value))
    return value


def oldest_first_assignment(max_layer: int) -> list[list[Base]]:
    require(type(max_layer) is int and 1 <= max_layer <= 250, max_layer)
    backlog: list[Base] = []
    assignment: list[list[Base]] = []
    for k in range(1, max_layer + 1):
        candidates = backlog + newborn_bases(k)
        require(len(candidates) == backlog_count(k - 1) + newborn_count(k), k)
        selected = candidates[:k - 1]
        backlog = candidates[k - 1:]
        require(len(selected) == k - 1 and len(backlog) == backlog_count(k), k)
        require(all(minimum_layer(base) <= k for base in selected), k)
        assignment.append(selected)
    return assignment


def recursive_lifts(n: int, base: Base) -> int:
    require(type(n) is int and n >= first_deep_order(base), (n, base))
    lifts = n - 1 - base[1]
    require(lifts >= (0 if base[0] == "j1" else 1), (n, base, lifts))
    return lifts


def recursive_prepend(order: int, base: Partition, lifts: int) -> Partition:
    require(sum(base) == order * order - 3 and lifts >= 0, (order, lifts))
    prefix = tuple(2 * current - 1 for current in range(order + lifts, order, -1))
    target = prefix + base
    strict(target)
    require(sum(target) == (order + lifts) ** 2 - 3, (order, lifts, target))
    return target


def base_target(n: int, base: Base) -> Partition:
    lifts = recursive_lifts(n, base)
    kind, order, i, j = base
    partition = j1_partition(order) if kind == "j1" else pair_partition(order, i, j)
    target = (2 * n - 2,) + recursive_prepend(order, partition, lifts)
    strict(target)
    require(sum(target) == n * n - 4, (n, base, target))
    return target


def layer_exponent(n: int, k: int) -> int:
    return n * n - 2 * n - 2 * (k - 1)


def layer_defect(n: int, k: int) -> int:
    value = (n * n - 4 - layer_exponent(n, k)) // 2
    require(value == n + k - 3, (n, k, value))
    return value


def direct_deep_targets(n: int) -> set[Partition]:
    require(type(n) is int and 3 <= n <= DIRECT_MAX_ORDER, n)
    rows = [row for row in area_three_records(n - 1) if row["tail_deficit"] in (1, 3)]
    targets = {(2 * n - 2,) + tuple(row["partition"]) for row in rows}
    require(len(targets) == 1 + area_three_count(n - 2), (n, len(targets)))
    return targets


def deadline_layer(x: int) -> int:
    E = eligible_count(x)
    lo, hi = 1, 1
    while cumulative_quota(hi) < E:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if cumulative_quota(mid) >= E:
            hi = mid
        else:
            lo = mid + 1
    require(cumulative_quota(lo - 1) < E <= cumulative_quota(lo), (x, E, lo))
    return lo


def radical_deadline_layer(x: int) -> int:
    discriminant = 1 + 8 * eligible_count(x)
    root = math.isqrt(discriminant)
    value = (root + 2) // 2 if root * root == discriminant else (root + 1) // 2 + 1
    require(value == deadline_layer(x), (x, value, deadline_layer(x)))
    return value


def forced_waiting_count(x: int) -> int:
    L = deadline_layer(x)
    value = eligible_count(x) - cumulative_quota(L - 1)
    require(value > 0, (x, L, value))
    return value


def assignment_locations(assignment: list[list[Base]]) -> dict[Base, int]:
    locations: dict[Base, int] = {}
    for k, layer in enumerate(assignment, 1):
        require(len(layer) == k - 1, (k, len(layer)))
        for base in layer:
            require(base not in locations and minimum_layer(base) <= k, (k, base))
            locations[base] = k
    require(len(locations) == cumulative_quota(len(assignment)), len(assignment))
    return locations


def cross_cohort_swap_assignment(oldest: list[list[Base]]) -> list[list[Base]]:
    result = [list(layer) for layer in oldest]
    require(result[1] == [j1(2)] and result[2] == [j1(3), j1(4)], result[:3])
    result[1] = [j1(3)]
    result[2] = [j1(2), j1(4)]
    return result


def within_cohort_swap_assignment(oldest: list[list[Base]]) -> list[list[Base]]:
    result = [list(layer) for layer in oldest]
    j3, j4, j5 = j1(3), j1(4), j1(5)
    p3, p4 = pair(3, 2, 3), pair(4, 2, 3)
    require(result[2] == [j3, j4] and result[3] == [p3, j5, p4], result[:4])
    require(minimum_layer(j4) == minimum_layer(p3) == 3, "same cohort required")
    result[2] = [j3, p3]
    result[3] = [j4, j5, p4]
    return result


def completion_layer(locations: dict[Base, int], x: int) -> int:
    cohort = eligible_bases(x)
    require(all(base in locations for base in cohort), (x, "missing base"))
    return max(locations[base] for base in cohort)


def cohort_certificate(oldest: list[list[Base]], within: list[list[Base]],
                       cross: list[list[Base]]) -> tuple[list[dict], dict]:
    locations = {"oldest_first": assignment_locations(oldest),
                 "within_cohort_J4_P3_swap": assignment_locations(within),
                 "cross_cohort_J2_J3_swap": assignment_locations(cross)}
    unions = [set(rows) for rows in locations.values()]
    require(unions[0] == unions[1] == unions[2], "assignment unions differ")
    largest = set(eligible_bases(MAX_COHORT))
    require(largest <= unions[0], "finite coverage failed")
    rows = []
    first_cross_failure = None
    for x in range(1, MAX_COHORT + 1):
        E, L = eligible_count(x), deadline_layer(x)
        before, at = cumulative_quota(L - 1), cumulative_quota(L)
        completions = {name: completion_layer(place, x) for name, place in locations.items()}
        require(completions["oldest_first"] == L, (x, "oldest"))
        require(completions["within_cohort_J4_P3_swap"] == L, (x, "within"))
        if completions["cross_cohort_J2_J3_swap"] != L and first_cross_failure is None:
            first_cross_failure = x
        rows.append({
            "cohort_x": x, "eligible_count_E_x": E, "newborn_count_N_x": newborn_count(x),
            "universal_deadline_L_x": L,
            "radical_deadline_matches": radical_deadline_layer(x) == L,
            "quota_before_deadline": before, "quota_at_deadline": at,
            "forced_waiting_before_deadline": E - before, "slack_at_deadline": at - E,
            "oldest_first_completion": completions["oldest_first"],
            "within_cohort_swap_completion": completions["within_cohort_J4_P3_swap"],
            "cross_cohort_swap_completion": completions["cross_cohort_J2_J3_swap"],
            "oldest_first_is_optimal": True, "within_cohort_swap_is_optimal": True,
            "cross_cohort_swap_is_optimal": completions["cross_cohort_J2_J3_swap"] == L,
        })
        require(rows[-1]["forced_waiting_before_deadline"] == forced_waiting_count(x), x)
    require(first_cross_failure == 1 and rows[0]["cross_cohort_swap_completion"] == 3,
            first_cross_failure)
    return rows, {
        "cohorts_checked": MAX_COHORT,
        "eligible_bases_in_largest_checked_union": len(largest),
        "selected_bases_in_each_finite_assignment": len(unions[0]),
        "maximum_optimal_deadline": deadline_layer(MAX_COHORT),
        "oldest_first_pointwise_optimal": True,
        "within_cohort_swap_pointwise_optimal": True,
        "cross_cohort_swap_first_optimality_failure": first_cross_failure,
        "finite_checks_reinforce_but_do_not_replace_arbitrary_order_proof": True,
    }


def layer_sample(assignment: list[list[Base]], through: int = 5) -> list[dict]:
    return [{"k": k, "bases": [base_record(base) for base in assignment[k - 1]]}
            for k in range(1, through + 1)]


def stable_census(oldest: list[list[Base]], within: list[list[Base]],
                  cross: list[list[Base]]) -> list[dict]:
    assignments = (("oldest_first", oldest), ("within_cohort_J4_P3_swap", within),
                   ("cross_cohort_J2_J3_swap", cross))
    census = []
    for n in range(3, STABLE_MAX_ORDER + 1):
        direct = direct_deep_targets(n) if n <= DIRECT_MAX_ORDER else None
        expected = math.comb(n - 2, 2)
        for name, assignment in assignments:
            targets = [base_target(n, base) for k in range(1, n - 1)
                       for base in assignment[k - 1]]
            require(len(targets) == len(set(targets)) == expected, (name, n))
            if direct is not None:
                require(set(targets) <= direct, (name, n, "outside deep class"))
        census.append({"n": n, "stable_layers": n - 2,
                       "selected_target_total_per_assignment": expected,
                       "all_targets_distinct_per_assignment": True,
                       "direct_deep_membership_checked_for_all_three": direct is not None})
    return census


def target_alternatives(oldest: list[list[Base]], within: list[list[Base]],
                        cross: list[list[Base]]) -> dict:
    order4 = []
    for name, assignment in (("oldest_first", oldest),
                             ("within_cohort_J4_P3_swap", within),
                             ("cross_cohort_J2_J3_swap", cross)):
        base = assignment[1][0]
        order4.append({"assignment": name, "base": base_record(base),
                       "target": list(base_target(4, base)),
                       "conditional_second_exponent": layer_exponent(4, 2),
                       "conditional_size_defect": layer_defect(4, 2),
                       "cohort_deadline_optimal": name != "cross_cohort_J2_J3_swap"})
    require(order4[0]["target"] == order4[1]["target"] == [6, 5, 1] and
            order4[2]["target"] == [6, 3, 2, 1], order4)
    deep4 = direct_deep_targets(4)
    require(len(deep4) == 2 and {tuple(row["target"]) for row in order4} == deep4, deep4)
    order5 = []
    for name, assignment in (("oldest_first", oldest),
                             ("within_cohort_J4_P3_swap", within)):
        targets = [base_target(5, base) for base in assignment[2]]
        order5.append({"assignment": name, "layer": 3,
                       "targets": [list(target) for target in targets],
                       "conditional_second_exponent": layer_exponent(5, 3),
                       "conditional_size_defect": layer_defect(5, 3),
                       "cohort_deadline_optimal": True})
    require(order5[0]["targets"] == [[8, 7, 3, 2, 1], [8, 5, 4, 3, 1]] and
            order5[1]["targets"] == [[8, 7, 3, 2, 1], [8, 7, 4, 2]], order5)
    deep5 = direct_deep_targets(5)
    require(len(deep5) == 4 and
            {tuple(target) for row in order5 for target in row["targets"]} <= deep5, deep5)
    return {
        "order_4": {"deep_class_total": len(deep4), "alternatives": order4,
                    "deadline_optimal_rules_conditionally_select": [6, 5, 1],
                    "cross_cohort_swap_is_excluded_by_deadline_optimality": True,
                    "actual_target_choice_proved": False},
        "order_5": {"deep_class_total": len(deep5), "layer": 3,
                    "optimal_assignment_alternatives": order5,
                    "deadline_optimal_assignment_is_unique": False,
                    "actual_target_choice_proved": False},
    }


def permutation_certificate(oldest: list[list[Base]]) -> list[dict]:
    locations = assignment_locations(oldest)
    rows = []
    for m in range(1, PERMUTATION_FORMULA_MAX_COHORT + 1):
        cohort = newborn_bases(m)
        slots = [locations[base] for base in cohort]
        multiplicities = Counter(slots)
        numerator = math.factorial(len(cohort))
        denominator = math.prod(math.factorial(value) for value in multiplicities.values())
        require(numerator % denominator == 0, m)
        variants = numerator // denominator
        row = {
            "cohort": m, "cohort_size": len(cohort),
            "layer_multiplicities": [{"layer": layer, "count": count}
                                     for layer, count in sorted(multiplicities.items())],
            "distinct_assignments_generated_by_within_cohort_permutations": variants,
            "formula": "N_m! / product_k a_(m,k)!",
            "all_preserve_eligibility_quotas_coverage_and_every_cohort_completion": True,
            "not_a_count_of_all_optimal_assignments": True,
        }
        if m <= PERMUTATION_ENUMERATION_MAX_COHORT:
            sequences = set(itertools.permutations(slots))
            require(len(sequences) == variants, (m, len(sequences), variants))
            require(all(Counter(sequence) == multiplicities and
                        all(layer >= m for layer in sequence) for sequence in sequences), m)
            row["finite_permutations_explicitly_enumerated"] = len(sequences)
        else:
            row["finite_permutations_explicitly_enumerated"] = 0
        rows.append(row)
    require([row["distinct_assignments_generated_by_within_cohort_permutations"]
             for row in rows[:4]] == [1, 1, 2, 6], rows[:4])
    return rows


def growth_certificate() -> dict:
    samples = []
    for x in (1, 2, 3, 4, 5, 10, 20, 30, 40, 50):
        L = deadline_layer(x)
        ratio = Fraction(L * L, x ** 3)
        samples.append({"x": x, "L_x": L, "L_x_squared_over_x_cubed": str(ratio),
                        "L_x_squared_over_x_cubed_float_for_display_only": float(ratio)})
    examples = []
    for kind, constants in (("additive", (1, 2, 4)), ("multiplicative", (1, 2))):
        for C in constants:
            for x in range(1, MAX_COHORT + 1):
                L = deadline_layer(x)
                violated = L > x + C if kind == "additive" else L > C * x
                if violated:
                    examples.append({"bound_kind": kind, "constant_C": C,
                                     "first_x_in_certified_range": x, "L_x": L,
                                     "comparison_rhs": x + C if kind == "additive" else C * x,
                                     "universal_lower_bound_already_violates_bound": True})
                    break
            else:
                raise ValueError((kind, C, "no example"))
    return {
        "exact_asymptotic": "L(x)/x^(3/2) -> 1/sqrt(3)",
        "equivalent_squared_limit": "L(x)^2/x^3 -> 1/3",
        "universal_completion_liminf": "liminf M_kappa(x)/x^(3/2) >= 1/sqrt(3)",
        "oldest_and_within_cohort_swap_limit": "M(x)/x^(3/2) -> 1/sqrt(3)",
        "samples": samples, "finite_bound_counterexamples": examples,
        "uniform_additive_delay_bound_exists_for_any_full_assignment": False,
        "uniform_linear_in_earliest_layer_bound_exists_for_any_full_assignment": False,
        "asymptotic_proof_depends_on_finite_samples": False,
    }


def build_analysis() -> dict:
    max_layer = deadline_layer(MAX_COHORT)
    oldest = oldest_first_assignment(max_layer)
    within = within_cohort_swap_assignment(oldest)
    cross = cross_cohort_swap_assignment(oldest)
    cohorts, coverage_summary = cohort_certificate(oldest, within, cross)
    census = stable_census(oldest, within, cross)
    alternatives = target_alternatives(oldest, within, cross)
    permutations = permutation_certificate(oldest)
    growth = growth_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-cohort-deadline-acceleration-round114-v1",
            "round": 114, "date": "2026-12-03",
            "construction_reads_target_coefficients": False, "target_file_read": False,
            "saved_target_compared": False, "solver_used": False,
            "universal_cohort_deadline_proved": True,
            "oldest_first_pointwise_deadline_optimal_proved": True,
            "forced_superlinear_acceleration_proved": True,
            "within_cohort_permutation_freedom_proved": True,
            "second_deadline_optimal_assignment_constructed": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False, "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "generation": {
            "cohorts": [1, MAX_COHORT], "finite_assignment_layers": [1, max_layer],
            "stable_census_orders": [3, STABLE_MAX_ORDER],
            "direct_target_orders": [3, DIRECT_MAX_ORDER],
            "permutation_formula_cohorts": [1, PERMUTATION_FORMULA_MAX_COHORT],
            "permutation_enumeration_cohorts": [1, PERMUTATION_ENUMERATION_MAX_COHORT],
        },
        "definitions": {
            "eligible_count": "E_x=x+C(x,3)", "newborn_count": "N_x=1+C(x-1,2)",
            "cohort_completion": "M_kappa(x)=max{kappa(base): minimum_layer(base)<=x}",
            "universal_deadline": "L(x)=min{K:C(K,2)>=E_x}=ceil((1+sqrt(1+8E_x))/2)",
            "forced_waiting": "at least E_x-C(L(x)-1,2)>0 bases have layer>=L(x)",
            "deadline_optimal": "M_kappa(x)=L(x) for every x",
            "oldest_first": "Round-113 oldest-first full assignment",
            "within_cohort_swap": "exchange J_4 and P_(3;2,3) between layers 3 and 4",
            "cross_cohort_swap": "Round-113 exchange of J_2 and J_3 between layers 2 and 3",
            "conditional_exponent": "n^2-2n-2(k-1)", "conditional_defect": "n+k-3",
        },
        "arbitrary_order_theorems": {
            "every_full_assignment_has_M_kappa_x_at_least_L_x": True,
            "oldest_first_attains_every_universal_cohort_deadline": True,
            "deadline_squared_asymptotic": "L(x)^2/x^3 -> 1/3",
            "no_full_assignment_has_uniformly_bounded_additive_delay": True,
            "no_full_assignment_has_uniform_linear_layer_bound_in_earliest_eligibility": True,
            "cross_cohort_J2_J3_swap_is_not_deadline_optimal": True,
            "within_cohort_layer_label_permutations_preserve_deadline_optimality": True,
            "at_least_two_pointwise_deadline_optimal_full_assignments_exist": True,
            "deadline_optimality_determines_actual_target_rule": False,
        },
        "cohort_deadlines": cohorts, "coverage_summary": coverage_summary,
        "assignment_samples_through_layer_5": {
            "oldest_first": layer_sample(oldest),
            "within_cohort_J4_P3_swap": layer_sample(within),
            "cross_cohort_J2_J3_swap": layer_sample(cross),
        },
        "stable_census_shared_counts": census, "target_alternatives": alternatives,
        "within_cohort_permutation_certificates": permutations,
        "growth_certificate": growth,
        "summary": {
            "cohorts_certified": MAX_COHORT, "maximum_cohort_deadline": max_layer,
            "eligible_bases_fully_covered_through_cohort_50": eligible_count(MAX_COHORT),
            "deadline_optimal_assignments_explicitly_constructed": 2,
            "cross_cohort_swap_first_optimality_failure": 1,
            "order_4_deadline_optimal_alternative": [6, 5, 1],
            "order_5_deadline_optimal_target_patterns": 2,
            "within_cohort_permutation_variants_at_cohort_10":
                permutations[-1]["distinct_assignments_generated_by_within_cohort_permutations"],
            "stable_census_orders": STABLE_MAX_ORDER - 2,
            "direct_target_orders": DIRECT_MAX_ORDER - 2,
            "uniform_additive_delay_possible": False,
            "uniform_linear_layer_bound_possible": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
    }


def verify(path: Path) -> dict:
    raw_text = path.read_text(encoding="utf-8")
    require(hashlib.sha256(raw_text.encode("utf-8")).hexdigest() == EXPECTED_HASH,
            "witness hash mismatch")
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    require(raw == rebuilt, "full witness differs from independent reconstruction")
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, separators=(",", ":")) + "\n"
    require(rebuilt_text == raw_text, "independent reconstruction is not byte-identical")
    return {"status": "ok", "path": str(path), "bytes": len(raw_text.encode("utf-8")),
            "sha256": EXPECTED_HASH, "full_witness_reconstructed": True,
            "byte_identical_reconstruction": True, "project_module_imported": False,
            "target_file_read": False, "solver_used": False, **rebuilt["summary"]}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    args = parser.parse_args()
    print(json.dumps(verify(Path(args.witness)), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
