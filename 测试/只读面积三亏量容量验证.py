#!/usr/bin/env python3
"""Independent standard-library replay of the round-106 witness.

No project module or saved target polynomial is imported.  Staircase losses,
Sylvester's map, bounded active partitions, source/target censuses, capacity
formulas, and every JSON field are independently reconstructed.
"""

import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "见证" / "行运动" / "面积三亏量容量断崖.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def staircase(n):
    require(type(n) is int and n >= 1, n)
    return tuple(range(2 * n - 1, 0, -2))


def alternating(partition):
    return sum(partition[0::2]) - sum(partition[1::2])


def fits(n, partition):
    if len(partition) > n:
        return False
    if any(type(part) is not int or part <= 0 for part in partition):
        return False
    if any(partition[i] <= partition[i + 1] for i in range(len(partition) - 1)):
        return False
    return all(part <= 2 * n - 2 * index - 1
               for index, part in enumerate(partition))


def strict_partitions(size):
    if size == 0:
        return [()]
    output = []

    def visit(remaining, upper, prefix):
        if remaining == 0:
            output.append(tuple(prefix))
            return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part - 1, prefix + [part])

    visit(size, size, [])
    return output


def fitted_high(n):
    return [partition for size in range(2 * n)
            for partition in strict_partitions(size) if fits(n, partition)]


def conjugate(partition):
    require(all(partition[i] >= partition[i + 1]
                for i in range(len(partition) - 1)), partition)
    return tuple(sum(part >= column for part in partition)
                 for column in range(1, (partition[0] if partition else 0) + 1))


def odd_from_active(lam, k):
    require(type(k) is int and k >= 0, k)
    nu = conjugate(lam)
    theta = tuple(sorted([2 * part + 1 for part in nu] + [1] * k, reverse=True))
    require(active_pair_from_odd(theta) == (lam, k), (lam, k, theta))
    return theta


def active_pair_from_odd(theta):
    require(all(part > 0 and part % 2 for part in theta), theta)
    require(all(theta[i] >= theta[i + 1] for i in range(len(theta) - 1)), theta)
    k = sum(part == 1 for part in theta)
    nu = tuple((part - 1) // 2 for part in theta if part != 1)
    lam = conjugate(nu)
    require(sum(theta) == 2 * sum(lam) + (lam[0] if lam else 0) + k, theta)
    require(len(theta) == (lam[0] if lam else 0) + k, theta)
    return lam, k


def sylvester_image(theta):
    if not theta:
        return ()
    d = 0
    for j, part in enumerate(theta, 1):
        if part >= 2 * j - 1:
            d = j
        else:
            break
    require(d >= 1, theta)
    epsilon = int(theta[d - 1] == 2 * d - 1)
    transposed = conjugate(theta)

    def conjugate_part(k):
        return transposed[k - 1] if 1 <= k <= len(transposed) else 0

    image = []
    for j in range(1, d + 1):
        image.append((theta[j - 1] + 1) // 2
                     + conjugate_part(2 * j - 1) - 2 * j + 1)
        if j <= d - epsilon:
            image.append((theta[j - 1] - 1) // 2
                         + conjugate_part(2 * j + 1) - 2 * j + 1)
    result = tuple(image)
    require(sum(result) == sum(theta) and alternating(result) == len(theta), theta)
    require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    return result


def bounded_partitions(size, max_part):
    require(type(size) is int and size >= 0, size)
    require(type(max_part) is int and max_part >= 0, max_part)
    if size == 0:
        return [()]
    if max_part == 0:
        return []
    output = []

    def visit(remaining, upper, prefix):
        if remaining == 0:
            output.append(tuple(prefix))
            return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part, prefix + [part])

    visit(size, max_part, [])
    require(len(output) == len(set(output)), (size, max_part))
    return output


def p3(size):
    require(type(size) is int and size >= 0, size)
    direct = sum((size - 3 * threes) // 2 + 1
                 for threes in range(size // 3 + 1))
    closed = ((size + 3) ** 2 + 6) // 12
    require(direct == closed, (size, direct, closed))
    return direct


def F2(bound):
    require(type(bound) is int, bound)
    if bound < 0:
        return 0
    closed = (bound + 2) ** 2 // 4
    direct = sum(size // 2 + 1 for size in range(bound + 1))
    require(closed == direct, (bound, closed, direct))
    return closed


def F3(bound):
    require(type(bound) is int, bound)
    return sum(p3(size) for size in range(bound + 1)) if bound >= 0 else 0


def target_count(n):
    require(type(n) is int and n >= 1, n)
    return 0 if n == 1 else n - 1 + math.comb(n, 3)


def nonrecursive_capacity(n):
    require(type(n) is int and n >= 2, n)
    return 1 + math.comb(n - 1, 2)


def excess_source_count(n):
    require(type(n) is int and n >= 2, n)
    return F3(n - 8)


def source_count(n):
    return nonrecursive_capacity(n) + excess_source_count(n)


def residual_count(n):
    return target_count(n) - source_count(n)


def target_records(n):
    require(type(n) is int and n >= 1, n)
    if n == 1:
        return []
    full = staircase(n)
    records = []

    def visit(row, remaining, parts, losses):
        if row == n:
            if remaining:
                return
            partition = tuple(part for part in parts if part)
            if not fits(n, partition) or sum(partition) != n * n - 3:
                return
            deficit = sum(losses[1:])
            first = partition[0] if partition else 0
            require(first == 2 * n - 1 - 3 + deficit,
                    (n, partition, losses, "first-part formula"))
            records.append({"partition": list(partition), "row_losses": losses,
                            "first_row_loss": losses[0], "tail_deficit": deficit,
                            "loss_class": "recursive" if deficit == 3 else "nonrecursive"})
            return
        for loss in range(min(3, remaining, full[row]) + 1):
            part = full[row] - loss
            if parts and parts[-1] <= part:
                continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])

    visit(0, 3, [], [])
    records.sort(key=lambda row: tuple(row["partition"]), reverse=True)
    require(len(records) == len({tuple(row["partition"]) for row in records}), n)
    return records


def target_certificate(n, direct=False, include_records=False):
    require(type(n) is int and n >= 2, n)
    Q = nonrecursive_capacity(n)
    previous = target_count(n - 1)
    histogram = {1: 1, 2: math.comb(n - 1, 2), 3: previous}
    histogram = {key: value for key, value in histogram.items() if value}
    count = target_count(n)
    require(count == Q + previous, (n, count, Q, previous))
    records = target_records(n) if direct or include_records else None
    if records is not None:
        actual = {}
        for row in records:
            j = row["tail_deficit"]
            actual[j] = actual.get(j, 0) + 1
            losses = row["row_losses"]
            if j == 1:
                require(losses == [2, 1] + [0] * (n - 2), (n, row))
            elif j == 2:
                require(losses[0] == 1 and sorted(losses[1:], reverse=True) ==
                        [1, 1] + [0] * (n - 3), (n, row))
            else:
                require(j == 3 and losses[0] == 0 and sum(losses) == 3, (n, row))
        require(len(records) == count and actual == histogram,
                (n, len(records), count, actual, histogram))
    result = {"n": n, "target_count": count,
              "closed_target_count": "n-1+binomial(n,3)",
              "nonrecursive_target_count": Q, "recursive_target_count": previous,
              "tail_deficit_histogram": {str(key): value for key, value in histogram.items()},
              "target_recursion": "c_n=Q_n+c_(n-1), Q_n=1+binomial(n-1,2)",
              "direct_enumeration_checked": records is not None}
    if include_records:
        result["records"] = records
    return result


def source_records(n):
    require(type(n) is int and n >= 2, n)
    records = []
    for size in range(n - 1):
        for lam in bounded_partitions(size, 3):
            largest = lam[0] if lam else 0
            k = 3 - largest
            theta = odd_from_active(lam, k)
            source = sylvester_image(theta)
            require(fits(n, source) and sum(source) < 2 * n, (n, lam, source))
            require(alternating(source) == 3 and sum(source) == 3 + 2 * size,
                    (n, lam, source))
            require(active_pair_from_odd(theta) == (lam, k), (n, lam, k, theta))
            multiplicity = lam.count(3)
            category = ("no_three" if multiplicity == 0 else
                        "exactly_one_three" if multiplicity == 1 else
                        "at_least_two_threes")
            records.append({"active_lambda": list(lam), "active_lambda_size": size,
                            "active_k": k, "part_three_multiplicity": multiplicity,
                            "source_category": category, "source": list(source),
                            "source_size": 3 + 2 * size,
                            "second_exponent_conditional_on_C002": n * n - 3 - 2 * size})
    require(len(records) == len({tuple(row["source"]) for row in records}), n)
    return records


def capacity_certificate(n, direct=False, include_records=False):
    require(type(n) is int and n >= 2, n)
    Q = nonrecursive_capacity(n)
    D = excess_source_count(n)
    no_three = F2(n - 2)
    one_three = F2(n - 5)
    require(no_three + one_three == Q, (n, no_three, one_three, Q))
    S = source_count(n)
    R = residual_count(n)
    previous = target_count(n - 1)
    require(S == Q + D and R == previous - D, (n, S, Q, D, R, previous))
    require(R == math.comb(n - 1, 3) + n - 2 - F3(n - 8), (n, R))
    require((D > 0) == (n >= 8), (n, D))
    records = source_records(n) if direct or include_records else None
    if records is not None:
        categories = {name: sum(row["source_category"] == name for row in records)
                      for name in ["no_three", "exactly_one_three", "at_least_two_threes"]}
        require(len(records) == S, (n, len(records), S))
        require(categories == {"no_three": no_three, "exactly_one_three": one_three,
                               "at_least_two_threes": D},
                (n, categories, no_three, one_three, D))
        for row in records:
            lam = tuple(row["active_lambda"])
            if row["source_category"] == "at_least_two_threes":
                require(lam[:2] == (3, 3) and sum(lam[2:]) <= n - 8, (n, row))
    result = {
        "n": n, "target_count": target_count(n), "source_count": S,
        "nonrecursive_target_capacity": Q, "no_three_source_count": no_three,
        "exactly_one_three_source_count": one_three,
        "at_least_two_three_source_count": D,
        "nonrecursive_source_capacity_identity":
            "F2(n-2)+F2(n-5)=1+binomial(n-1,2)",
        "minimum_sources_sent_to_recursive_j3_by_any_full_fiber_injection": D,
        "recursive_target_capacity": previous, "residual_target_count": R,
        "closed_residual_count": "binomial(n-1,3)+n-2-F3(n-8)",
        "capacity_cliff_starts_at_order": 8,
        "nonrecursive_capacity_insufficient": n >= 8,
        "capacity_compatible_but_bijection_not_constructed": 2 <= n <= 7,
        "complete_source_fiber_injection_constructed": False,
        "nonrecursive_source_target_bijection_constructed": False,
        "arbitrary_injection_forces_particular_excess_source": False,
        "conditional_residual_deficit_lower_bound": n - 1 if R else None,
        "conditional_residual_second_exponent_upper_bound": n * n - 2 * n - 1 if R else None,
        "residual_exponents_conditional_on_C002_and_symmetry": True,
        "individual_residual_exponents_determined": False,
        "direct_source_enumeration_checked": records is not None}
    if include_records:
        result["records"] = records
    return result


def recursive_tail_certificate(n):
    require(type(n) is int and n >= 2, n)
    records = target_records(n)
    recursive = [row for row in records if row["tail_deficit"] == 3]
    tails = [tuple(row["partition"][1:]) for row in recursive]
    expected = [tuple(row["partition"]) for row in target_records(n - 1)]
    require(len(tails) == len(set(tails)) and set(tails) == set(expected),
            (n, tails, expected))
    for row in recursive:
        require(row["partition"][0] == 2 * n - 1 and row["row_losses"][0] == 0,
                (n, row))
    return {"n": n, "recursive_targets": len(recursive),
            "lower_order_targets": len(expected), "tail_deletion_is_bijection": True}


def verify_order(n):
    require(type(n) is int and n >= 1, n)
    actual = [mu for mu in fitted_high(n) if alternating(mu) == 3]
    if n == 1:
        require(not actual and not target_records(n), (n, actual))
        return {"n": n, "area_three_targets": 0, "high_alpha_three_sources": 0,
                "target_classification_checked": True, "source_census_checked": True,
                "recursive_tail_bijection_checked": False}
    target = target_certificate(n, direct=True)
    source = capacity_certificate(n, direct=True)
    generated = [tuple(row["source"]) for row in source_records(n)]
    require(set(generated) == set(actual) and len(generated) == len(actual),
            (n, generated, actual))
    recursion = recursive_tail_certificate(n)
    return {"n": n, "area_three_targets": target["target_count"],
            "high_alpha_three_sources": source["source_count"],
            "target_classification_checked": True, "source_census_checked": True,
            "recursive_tail_bijection_checked": recursion["tail_deletion_is_bijection"]}


def order_eight_excess_certificate():
    n = 8
    require(excess_source_count(n) == 1 and residual_count(n) == 40, n)
    lam = (3, 3)
    k = 0
    theta = odd_from_active(lam, k)
    source = sylvester_image(theta)
    require(theta == (5, 5, 5) and source == (5, 4, 3, 2, 1), (theta, source))
    require(fits(n, source) and sum(source) < 2 * n, source)
    require(alternating(source) == 3 and sum(source) == 15, source)
    require(active_pair_from_odd(theta) == (lam, k), source)
    excess = [row for row in source_records(n)
              if row["source_category"] == "at_least_two_threes"]
    require(len(excess) == 1 and tuple(excess[0]["active_lambda"]) == lam, excess)
    return {"n": n, "active_lambda": [3, 3], "active_k": k,
            "odd_partition": list(theta), "strict_source": list(source),
            "source_size": 15, "second_exponent_conditional_on_C002": 49,
            "unique_at_least_two_threes_representative": True,
            "unique_excess_under_at_most_one_three_priority_filter": True,
            "forced_to_recursive_class_in_every_arbitrary_injection": False,
            "every_full_fiber_injection_requires_at_least_one_recursive_target": True,
            "nonrecursive_capacity": 22, "source_count": 23, "target_count": 63,
            "residual_target_count": 40}


def build(max_n=7):
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    target_details = [target_certificate(n, direct=True, include_records=True)
                      for n in range(2, 21)]
    source_details = [capacity_certificate(n, direct=True, include_records=True)
                      for n in range(2, 21)]
    formula_orders = [capacity_certificate(n) for n in range(2, 101)]
    target_formulas = [target_certificate(n) for n in range(2, 101)]
    recursions = [recursive_tail_certificate(n) for n in range(2, 21)]
    detailed_targets = sum(len(row["records"]) for row in target_details)
    detailed_sources = sum(len(row["records"]) for row in source_details)
    return {
        "metadata": {
            "witness_kind": "area-three-deficit-capacity-cliff-round106-v1",
            "round": 106, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "area_three_classification_proved_for_arbitrary_order": True,
            "capacity_cliff_is_unconditional_combinatorics": True,
            "C002_proved_or_disproved": False,
            "residual_exponents_conditional_on_C002_and_symmetry": True,
            "individual_residual_exponents_determined": False,
            "unique_excess_representative_forced_in_every_injection": False,
            "complete_area_three_fiber_injection_constructed": False,
            "nonrecursive_bijection_constructed_for_orders_two_through_seven": False,
            "global_path_partner_involution_constructed": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False},
        "generation": {"max_n": max_n, "detailed_orders_through": 20,
                       "formula_orders_through": 100},
        "general_formulas": {
            "target_recursion": "c_n=1+binomial(n-1,2)+c_(n-1), c_1=0",
            "target_count": "c_n=n-1+binomial(n,3)",
            "deficit_histogram": "j=1:1; j=2:binomial(n-1,2); j=3:c_(n-1)",
            "source_parametrization": "parts(lambda)<=3, r=|lambda|<=n-2, k=3-lambda_1, h=3+2r",
            "nonrecursive_capacity": "Q_n=1+binomial(n-1,2)",
            "source_categories": "no 3:F2(n-2); one 3:F2(n-5); at least two 3s:F3(n-8)",
            "source_count": "S_n=Q_n+D_n, D_n=F3(n-8)",
            "capacity_cliff": "D_n=0 for 2<=n<=7; D_n>=1 for n>=8",
            "residual_count": "R_n=binomial(n-1,3)+n-2-F3(n-8)",
            "conditional_residual_bound": "deficit>=n-1 and second exponent<=n^2-2n-1",
            "order_eight_representative": "lambda=(3,3) -> strict source (5,4,3,2,1)"},
        "orders": orders, "target_detailed_orders": target_details,
        "source_detailed_orders": source_details, "target_formula_orders": target_formulas,
        "capacity_formula_orders": formula_orders, "recursive_tail_certificates": recursions,
        "order_eight_excess_certificate": order_eight_excess_certificate(),
        "summary": {
            "orders_enumerated": [1, max_n],
            "area_three_targets_in_low_orders": sum(row["area_three_targets"] for row in orders),
            "high_alpha_three_sources_in_low_orders": sum(row["high_alpha_three_sources"] for row in orders),
            "detailed_target_records": detailed_targets,
            "detailed_source_records": detailed_sources,
            "target_formula_orders": len(target_formulas),
            "capacity_formula_orders": len(formula_orders),
            "recursive_tail_bijections_checked": len(recursions),
            "capacity_cliff_order": 8,
            "order_eight_unique_excess_representative": [3, 3],
            "order_eight_strict_source": [5, 4, 3, 2, 1],
            "conditional_residual_exponent_bound": "n^2-2n-1",
            "natural_area_partner_constructed": False, "original_problem_solved": False}}


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = json.loads(path.read_text(encoding="utf-8"))
    rebuilt = build(raw.get("generation", {}).get("max_n"))
    require(raw == rebuilt, "witness differs from independent reconstruction")
    print(json.dumps({"status": "ok", "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                      "detailed_target_records": raw["summary"]["detailed_target_records"],
                      "detailed_source_records": raw["summary"]["detailed_source_records"],
                      "capacity_cliff_order": raw["summary"]["capacity_cliff_order"],
                      "project_module_imported": False, "target_file_read": False},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
