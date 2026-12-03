#!/usr/bin/env python3
"""Standard-library-only independent replay of the Round-115 witness.

No project module is imported, no saved target is read, and no file is written.
The verifier independently enumerates area-three targets, constructs the
J-simple type-oldest schedule, checks every stratified cohort deadline and the
exact slack dichotomy, replays target and growth certificates, and compares
the complete JSON byte for byte.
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
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四类型分层截止障碍.json"
EXPECTED_HASH = "5830b4156356400d9e84bdf48b7428509add734bd1c2d009eafdd124623bf87c"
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



def pair_eligible_count(x: int) -> int:
    require(type(x) is int and x >= 1, x)
    return math.comb(x, 3)


def pair_cumulative_quota(layers: int) -> int:
    require(type(layers) is int and layers >= 1, layers)
    return math.comb(layers - 1, 2)


def pair_backlog_count(layer: int) -> int:
    require(type(layer) is int and layer >= 1, layer)
    value = pair_eligible_count(layer) - pair_cumulative_quota(layer)
    require(value == math.comb(layer - 1, 3) and value >= 0, (layer, value))
    return value


def pair_deadline(x: int) -> int:
    need = pair_eligible_count(x)
    lo, hi = 1, 1
    while pair_cumulative_quota(hi) < need:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if pair_cumulative_quota(mid) >= need:
            hi = mid
        else:
            lo = mid + 1
    require(pair_cumulative_quota(lo) >= need and
            (lo == 1 or pair_cumulative_quota(lo - 1) < need), (x, need, lo))
    return lo


def j_simple_deadline(x: int) -> int:
    return max(x + 1, pair_deadline(x))


def deadline_slack(x: int) -> int:
    L = deadline_layer(x)
    value = cumulative_quota(L) - eligible_count(x)
    require(value >= 0, (x, L, value))
    return value


def type_margin(x: int) -> int:
    value = deadline_layer(x) - x - 1
    require(value >= 0, (x, value))
    return value


def deadline_gap(x: int) -> int:
    L, U = deadline_layer(x), j_simple_deadline(x)
    gap = U - L
    require(gap in (0, 1), (x, L, U, gap))
    require((gap == 0) == (deadline_slack(x) >= type_margin(x)), x)
    return gap


def j_simple_oldest_assignment(max_layer: int) -> list[list[Base]]:
    require(type(max_layer) is int and 3 <= max_layer <= 250, max_layer)
    pairs: list[Base] = []
    assignment: list[list[Base]] = []
    for k in range(1, max_layer + 1):
        if k == 1:
            assignment.append([])
            continue
        if k >= 3:
            pairs.extend(pair(k, i, j) for i in range(2, k)
                         for j in range(i + 1, k + 1))
        selected_pairs = pairs[:k - 2]
        pairs = pairs[k - 2:]
        row = [j1(k)] + selected_pairs
        require(len(row) == k - 1 and
                sum(base[0] == "j1" for base in row) == 1 and
                len(selected_pairs) == k - 2, (k, row))
        require(all(minimum_layer(base) <= k for base in row), (k, row))
        require(len(pairs) == pair_backlog_count(k), (k, len(pairs)))
        assignment.append(row)
    return assignment


def j_simple_locations(assignment: list[list[Base]]) -> dict[Base, int]:
    require(len(assignment) >= 3 and assignment[0] == [], len(assignment))
    for k, row in enumerate(assignment[1:], 2):
        require(len(row) == k - 1 and
                sum(base[0] == "j1" for base in row) == 1 and
                sum(base[0] == "pair" for base in row) == k - 2, (k, row))
    return assignment_locations(assignment)


def completion_layers(locations: dict[Base, int], x: int) -> dict[str, int]:
    eligible = eligible_bases(x)
    require(all(base in locations for base in eligible), (x, "missing bases"))
    j_bases = [j1(order) for order in range(2, x + 2)]
    pair_bases = [base for base in eligible if base[0] == "pair"]
    j_completion = max(locations[base] for base in j_bases)
    pair_completion = max((locations[base] for base in pair_bases), default=0)
    overall = max(locations[base] for base in eligible)
    require(overall == max(j_completion, pair_completion), x)
    return {"j_completion": j_completion, "pair_completion": pair_completion,
            "overall_completion": overall}


def cohort_certificate(assignment: list[list[Base]]) -> tuple[list[dict], dict]:
    locations = j_simple_locations(assignment)
    for order in range(2, MAX_COHORT + 2):
        require(locations[j1(order)] == order, order)
    rows = []
    for x in range(1, MAX_COHORT + 1):
        L, B, U = deadline_layer(x), pair_deadline(x), j_simple_deadline(x)
        E, pair_E = eligible_count(x), pair_eligible_count(x)
        H, D = deadline_slack(x), type_margin(x)
        completion = completion_layers(locations, x)
        expected_pair_completion = B if pair_E else 0
        require(completion == {"j_completion": x + 1,
                               "pair_completion": expected_pair_completion,
                               "overall_completion": U}, (x, completion, B, U))
        gap = deadline_gap(x)
        row = {
            "cohort_x": x,
            "eligible_count_E_x": E,
            "eligible_pair_count_C_x_3": pair_E,
            "unrestricted_deadline_L_x": L,
            "quota_before_unrestricted_deadline_Q_L_minus_1": cumulative_quota(L - 1),
            "pair_capacity_through_unrestricted_deadline": pair_cumulative_quota(L),
            "unrestricted_deadline_slack_H_x": H,
            "j_simple_type_margin_D_x": D,
            "pair_deadline_B_x": B,
            "j_simple_lower_bound_U_x": U,
            "type_oldest_j_completion": completion["j_completion"],
            "type_oldest_pair_completion": completion["pair_completion"],
            "type_oldest_overall_completion": completion["overall_completion"],
            "gap_U_minus_L": gap,
            "equality_iff_slack_at_least_type_margin": H >= D,
            "cohort_deadline_optimal_j_simple_assignment_possible": gap == 0,
        }
        require(row["equality_iff_slack_at_least_type_margin"] == (gap == 0), row)
        rows.append(row)
    failures = [row["cohort_x"] for row in rows if row["gap_U_minus_L"] == 1]
    require(failures[0] == 8, failures[:3])
    require(all(row["gap_U_minus_L"] == 0 for row in rows[:7]), rows[:8])
    first = rows[7]
    require((first["unrestricted_deadline_L_x"], first["j_simple_lower_bound_U_x"],
             first["pair_capacity_through_unrestricted_deadline"],
             first["eligible_pair_count_C_x_3"], first["unrestricted_deadline_slack_H_x"],
             first["j_simple_type_margin_D_x"]) == (12, 13, 55, 56, 2, 3), first)
    largest = set(eligible_bases(MAX_COHORT))
    require(largest <= set(locations), "finite full-coverage check failed")
    return rows, {
        "cohorts_checked": MAX_COHORT,
        "eligible_bases_in_largest_checked_union": len(largest),
        "selected_bases_in_finite_assignment": len(locations),
        "maximum_unrestricted_deadline": deadline_layer(MAX_COHORT),
        "maximum_j_simple_deadline": j_simple_deadline(MAX_COHORT),
        "first_cohort_with_strict_j_simple_penalty": failures[0],
        "cohorts_with_one_layer_penalty": len(failures),
        "penalty_cohorts": failures,
        "j_simple_pointwise_optimal_assignment_constructed": True,
        "j_simple_and_cohort_deadline_optimal_compatible": False,
        "finite_checks_reinforce_but_do_not_replace_arbitrary_order_proof": True,
    }


def layer_sample(assignment: list[list[Base]], through: int = 8) -> list[dict]:
    return [{"k": k, "j1_count": sum(base[0] == "j1" for base in assignment[k - 1]),
             "pair_count": sum(base[0] == "pair" for base in assignment[k - 1]),
             "bases": [base_record(base) for base in assignment[k - 1]]}
            for k in range(1, through + 1)]


def stable_census(assignment: list[list[Base]]) -> list[dict]:
    census = []
    for n in range(3, STABLE_MAX_ORDER + 1):
        targets = [base_target(n, base) for k in range(1, n - 1)
                   for base in assignment[k - 1]]
        expected = math.comb(n - 2, 2)
        require(len(targets) == expected and len(set(targets)) == expected, n)
        direct = n <= DIRECT_MAX_ORDER
        if direct:
            require(set(targets) <= direct_deep_targets(n), n)
        census.append({"n": n, "stable_layers": n - 2,
                       "selected_target_total": expected,
                       "all_targets_distinct": True,
                       "direct_deep_membership_checked": direct})
    return census


def target_certificate(assignment: list[list[Base]]) -> dict:
    rows = []
    expected = {
        (4, 2): [[6, 5, 1]],
        (5, 3): [[8, 7, 3, 2, 1], [8, 7, 4, 2]],
        (6, 4): [[10, 9, 5, 4, 3, 1], [10, 9, 6, 4, 2, 1],
                 [10, 9, 6, 4, 3]],
    }
    for (n, k), expected_targets in expected.items():
        targets = [base_target(n, base) for base in assignment[k - 1]]
        require([list(target) for target in targets] == expected_targets, (n, k, targets))
        require(set(targets) <= direct_deep_targets(n), (n, k))
        rows.append({"n": n, "k": k,
                     "bases": [base_record(base) for base in assignment[k - 1]],
                     "targets": [list(target) for target in targets],
                     "conditional_second_exponent": layer_exponent(n, k),
                     "conditional_size_defect": layer_defect(n, k),
                     "direct_deep_membership_checked": True,
                     "actual_target_choice_proved": False})
    oldest = oldest_first_assignment(6)
    within = within_cohort_swap_assignment(oldest)
    require(assignment[1] == within[1] == oldest[1], "order-four layer mismatch")
    require(assignment[2] == within[2] and assignment[2] != oldest[2], "order-five")
    require(assignment[3] != within[3] and assignment[3] != oldest[3], "order-six")
    j_counts = {
        "round114_oldest_first": [sum(base[0] == "j1" for base in row)
                                  for row in oldest[1:6]],
        "round114_within_cohort_swap": [sum(base[0] == "j1" for base in row)
                                        for row in within[1:6]],
        "round115_type_oldest": [sum(base[0] == "j1" for base in row)
                                 for row in assignment[1:6]],
    }
    require(j_counts["round115_type_oldest"] == [1, 1, 1, 1, 1], j_counts)
    require(any(count != 1 for count in j_counts["round114_oldest_first"]), j_counts)
    require(any(count != 1 for count in j_counts["round114_within_cohort_swap"]), j_counts)
    return {
        "early_type_oldest_targets": rows,
        "order_5_layer_3_matches_round114_within_cohort_swap": True,
        "order_6_layer_4_differs_from_both_round114_assignments": True,
        "j1_counts_in_layers_2_through_6": j_counts,
        "round114_oldest_first_is_j_simple": False,
        "round114_within_cohort_swap_is_j_simple": False,
        "round115_type_oldest_is_j_simple": True,
        "early_type_choice_extends_to_deadline_optimal_j_simple_assignment": False,
        "actual_target_choice_proved": False,
    }


def growth_certificate() -> dict:
    samples = []
    for x in (1, 2, 3, 4, 5, 6, 7, 8, 10, 20, 30, 40, 50):
        L, B, U = deadline_layer(x), pair_deadline(x), j_simple_deadline(x)
        b_ratio, u_ratio = Fraction(B * B, x ** 3), Fraction(U * U, x ** 3)
        samples.append({"x": x, "L_x": L, "B_x": B, "U_x": U,
                        "B_squared_over_x_cubed": str(b_ratio),
                        "U_squared_over_x_cubed": str(u_ratio),
                        "B_squared_over_x_cubed_float_for_display_only": float(b_ratio),
                        "U_squared_over_x_cubed_float_for_display_only": float(u_ratio)})
    examples = []
    for kind, constants in (("additive", (1, 2, 4)),
                            ("multiplicative", (1, 2))):
        for C in constants:
            for x in range(1, MAX_COHORT + 1):
                B = pair_deadline(x)
                rhs = x + C if kind == "additive" else C * x
                if B > rhs:
                    examples.append({"bound_kind": kind, "constant_C": C,
                                     "first_x_in_certified_range": x, "B_x": B,
                                     "comparison_rhs": rhs,
                                     "pair_capacity_lower_bound_already_violates_bound": True})
                    break
            else:
                raise ValueError((kind, C, "no pair growth example"))
    return {
        "pair_deadline_squared_asymptotic": "B(x)^2/x^3 -> 1/3",
        "j_simple_deadline_squared_asymptotic": "U(x)^2/x^3 -> 1/3",
        "same_leading_growth_as_unrestricted_deadline": True,
        "type_oldest_j1_delay": "kappa(J_b)=b=m(J_b)+1",
        "uniform_additive_pair_delay_bound_exists_within_j_simple": False,
        "uniform_linear_pair_layer_bound_exists_within_j_simple": False,
        "samples": samples,
        "finite_pair_bound_counterexamples": examples,
        "asymptotic_proof_depends_on_finite_samples": False,
    }


def build_analysis() -> dict:
    max_layer = j_simple_deadline(MAX_COHORT)
    assignment = j_simple_oldest_assignment(max_layer)
    cohorts, coverage = cohort_certificate(assignment)
    census = stable_census(assignment)
    targets = target_certificate(assignment)
    growth = growth_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-type-deadline-barrier-round115-v1",
            "round": 115, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "j_simple_full_assignment_constructed": True,
            "j_simple_pointwise_optimal_deadline_proved": True,
            "j_simple_unrestricted_deadline_dichotomy_proved": True,
            "j_simple_deadline_optimality_obstruction_proved": True,
            "pair_acceleration_within_j_simple_proved": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False,
            "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {
            "cohorts": [1, MAX_COHORT], "finite_assignment_layers": [1, max_layer],
            "stable_census_orders": [3, STABLE_MAX_ORDER],
            "direct_target_orders": [3, DIRECT_MAX_ORDER],
        },
        "definitions": {
            "j_simple": "every layer k>=2 has exactly one J base and k-2 pair bases",
            "pair_capacity": "sum_{k=2}^K(k-2)=C(K-1,2)",
            "pair_eligible_count": "C(x,3)",
            "pair_backlog_after_layer_k": "C(k-1,3)",
            "pair_deadline": "B(x)=min{K:C(K-1,2)>=C(x,3)}",
            "j_simple_deadline": "U(x)=max{x+1,B(x)}",
            "unrestricted_deadline": "L(x)=min{K:C(K,2)>=x+C(x,3)}",
            "slack": "H(x)=C(L(x),2)-E_x",
            "type_margin": "D(x)=L(x)-x-1",
            "dichotomy": "U=L if H>=D, and U=L+1 otherwise",
            "type_oldest": "J_b at layer b; oldest-first pairs in the remaining slots",
            "conditional_exponent": "n^2-2n-2(k-1)",
            "conditional_defect": "n+k-3",
        },
        "arbitrary_order_theorems": {
            "type_oldest_is_a_full_j_simple_assignment": True,
            "every_j_simple_assignment_has_completion_at_least_U_x": True,
            "type_oldest_attains_U_x_for_every_x": True,
            "U_x_is_L_x_or_L_x_plus_one": True,
            "equality_criterion_is_H_x_at_least_D_x": True,
            "no_j_simple_assignment_is_cohort_deadline_optimal": True,
            "first_strict_cohort_is_x_8": True,
            "pair_deadline_squared_limit_is_one_third": True,
            "j1_bases_can_all_have_delay_one": True,
            "pair_bases_in_j_simple_assignments_have_no_uniform_additive_delay_bound": True,
            "pair_bases_in_j_simple_assignments_have_no_uniform_linear_layer_bound": True,
            "j_simplicity_is_implied_by_actual_path_geometry": False,
            "type_oldest_determines_actual_target_rule": False,
        },
        "cohort_deadlines": cohorts,
        "coverage_summary": coverage,
        "type_oldest_assignment_through_layer_8": layer_sample(assignment),
        "stable_census": census,
        "target_certificate": targets,
        "growth_certificate": growth,
        "summary": {
            "cohorts_certified": MAX_COHORT,
            "maximum_unrestricted_deadline": deadline_layer(MAX_COHORT),
            "maximum_j_simple_deadline": max_layer,
            "eligible_bases_fully_covered_through_cohort_50": eligible_count(MAX_COHORT),
            "selected_bases_in_finite_assignment": cumulative_quota(max_layer),
            "first_j_simple_deadline_obstruction_cohort": 8,
            "unrestricted_deadline_at_first_obstruction": 12,
            "j_simple_deadline_at_first_obstruction": 13,
            "pair_capacity_deficit_at_first_obstruction": 1,
            "cohorts_with_one_layer_penalty_through_50": coverage["cohorts_with_one_layer_penalty"],
            "stable_census_orders": STABLE_MAX_ORDER - 2,
            "direct_target_orders": DIRECT_MAX_ORDER - 2,
            "j_simple_and_cohort_deadline_optimal_compatible": False,
            "uniform_bounded_pair_delay_possible_within_j_simple": False,
            "uniform_linear_pair_bound_possible_within_j_simple": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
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
