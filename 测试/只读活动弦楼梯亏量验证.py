#!/usr/bin/env python3
"""Standard-library-only independent replay of the round-102 witness."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "见证" / "行运动" / "活动弦楼梯亏量.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def partitions(size):
    require(type(size) is int and size >= 0, size)
    out = []

    def visit(remaining, largest, prefix):
        if remaining == 0:
            out.append(prefix)
            return
        for part in range(min(remaining, largest), 0, -1):
            visit(remaining - part, part, prefix + (part,))

    visit(size, size, ())
    return out


def validate_partition(partition, strict=False, odd=False):
    require(isinstance(partition, tuple), type(partition))
    require(all(type(x) is int and x > 0 for x in partition), partition)
    require(all(partition[i] >= partition[i + 1] for i in range(len(partition) - 1)), partition)
    if strict:
        require(all(partition[i] > partition[i + 1] for i in range(len(partition) - 1)), partition)
    if odd:
        require(all(x % 2 for x in partition), partition)


def alpha(partition):
    validate_partition(partition, strict=True)
    return sum(partition[0::2]) - sum(partition[1::2])


def conjugate(partition):
    validate_partition(partition)
    return tuple(sum(part >= column for part in partition)
                 for column in range(1, (partition[0] if partition else 0) + 1))


def odd_from_active(lam, k):
    validate_partition(lam)
    require(type(k) is int and k >= 0, k)
    parts = [2 * part + 1 for part in conjugate(lam)] + [1] * k
    return tuple(sorted(parts, reverse=True))


def sylvester(theta):
    validate_partition(theta, odd=True)
    if not theta:
        return ()
    d = 0
    for j, part in enumerate(theta, 1):
        if part >= 2 * j - 1:
            d = j
        else:
            break
    epsilon = int(theta[d - 1] == 2 * d - 1)
    transposed = conjugate(theta)

    def column(k):
        return transposed[k - 1] if 1 <= k <= len(transposed) else 0

    image = []
    for j in range(1, d + 1):
        image.append((theta[j - 1] + 1) // 2 + column(2 * j - 1) - 2 * j + 1)
        if j <= d - epsilon:
            image.append((theta[j - 1] - 1) // 2 + column(2 * j + 1) - 2 * j + 1)
    result = tuple(image)
    validate_partition(result, strict=True)
    require(sum(result) == sum(theta), (theta, result))
    require(alpha(result) == len(theta), (theta, result))
    return result


def shifted_cells(partition):
    return frozenset((row, row + offset) for row, part in enumerate(partition)
                     for offset in range(part))


def triangle(n):
    return frozenset((a, b) for a in range(n) for b in range(a, 2 * n - 1 - a))


def fitted(n, partition):
    return shifted_cells(partition) <= triangle(n)


def fitted_partitions(n):
    out = []

    def visit(row, previous, prefix):
        out.append(prefix)
        if row == n:
            return
        bound = 2 * n - 1 - 2 * row
        if previous is not None:
            bound = min(bound, previous - 1)
        for part in range(bound, 0, -1):
            visit(row + 1, part, prefix + (part,))

    visit(0, None, ())
    return sorted(out, reverse=True)


def active_pair(partition):
    size = sum(partition)
    a = alpha(partition)
    lambda_size = (size - a) // 2
    hits = []
    for lam in partitions(lambda_size):
        k = a - (lam[0] if lam else 0)
        if k >= 0 and sylvester(odd_from_active(lam, k)) == partition:
            hits.append((lam, k))
    require(len(hits) == 1, (partition, hits))
    return hits[0]


def high_partitions(n):
    return [mu for mu in fitted_partitions(n) if sum(mu) < 2 * n]


def ordinary_staircase(n):
    return tuple(range(n - 1, 0, -1))


def fits_ordinary_staircase(n, partition):
    validate_partition(partition)
    return (len(partition) <= n - 1 and
            all(part <= n - 1 - row for row, part in enumerate(partition)))


def deficit(n, partition):
    require(fits_ordinary_staircase(n, partition), (n, partition))
    m = n - 1
    padded = partition + (0,) * (m - len(partition))
    values = sorted((i - padded[m - i] for i in range(1, m + 1)), reverse=True)
    while values and values[-1] == 0:
        values.pop()
    result = tuple(values)
    require(sum(result) + sum(partition) == n * (n - 1) // 2, (n, partition, result))
    require(fits_ordinary_staircase(n, result), (n, partition, result))
    return result


def high_lambda(n):
    return {
        "n": n,
        "ordinary_staircase": list(ordinary_staircase(n)),
        "lambda_size_strictly_less_than_n": True,
        "length_at_most_lambda_size": True,
        "row_bound": "lambda_i<=r-i+1<=n-i for i<=length(lambda)",
        "every_high_active_lambda_fits": True,
    }


def mate(n, partition):
    require(sum(partition) < 2 * n and fitted(n, partition), (n, partition))
    size = sum(partition)
    a = alpha(partition)
    lam, k = active_pair(partition)
    r = sum(lam)
    require(r < n and fits_ordinary_staircase(n, lam), (n, partition, lam))
    transported = deficit(n, lam)
    first = transported[0] if transported else 0
    target_k = n + 2 * r - a - first
    target = None
    if target_k >= 0:
        target = sylvester(odd_from_active(transported, target_k))
        require(sum(target) == n * n - a, (n, partition, target))
        require(alpha(target) == n + 2 * r - a, (n, partition, target))
    target_fits = target is not None and fitted(n, target)
    return {
        "n": n,
        "partition": list(partition),
        "size": size,
        "alternating_sum": a,
        "active_lambda": list(lam),
        "active_lambda_size": r,
        "active_k": k,
        "high_active_lambda_fits_staircase": True,
        "transported_lambda": list(transported),
        "transported_lambda_size": sum(transported),
        "transported_lambda_first_part": first,
        "required_target_k": target_k,
        "target_partition": list(target) if target is not None else None,
        "target_size": sum(target) if target is not None else None,
        "target_alternating_sum": alpha(target) if target is not None else None,
        "target_fits_staircase": target_fits,
        "required_target_size": n * n - a,
        "source_high_alpha_value_conditional_on_C002": True,
        "transport_is_injective_on_active_lambdas": False,
    }


def one_part(n, a):
    require(type(a) is int and 0 <= a < 2 * n, (n, a))
    partition = () if a == 0 else (a,)
    row = mate(n, partition)
    require(row["active_lambda"] == [] and row["active_k"] == a, (n, a, row))
    require(row["transported_lambda"] == list(ordinary_staircase(n)), (n, a, row))
    require(row["required_target_k"] == 1 - a, (n, a, row))
    expected = None
    if a == 0:
        expected = tuple(range(2 * n - 1, 0, -2))
    elif a == 1:
        expected = () if n == 1 else (2 * n - 2,) + tuple(range(2 * n - 3, 0, -2))
    if expected is not None:
        require(row["target_partition"] == list(expected), (n, a, row))
        require(row["target_fits_staircase"], (n, a, row))
    return {
        "n": n,
        "a": a,
        "source_partition": list(partition),
        "source_second_exponent": a,
        "source_value_is_conditional_on_C002": a >= 3,
        "transported_lambda": row["transported_lambda"],
        "required_target_k": row["required_target_k"],
        "required_target_size": n * n - a,
        "target_partition": row["target_partition"],
        "target_fits_staircase": row["target_fits_staircase"],
        "is_obstruction": a >= 2,
        "is_unconditional_longest_string_obstruction": a == 2 and n >= 2,
        "endpoint_target_is_full_or_first_part_reduced_staircase": a <= 1,
    }


def two_part(n, a):
    require(type(a) is int and a >= 2 and a + 1 < 2 * n, (n, a))
    row = mate(n, (a, 1))
    require(row["active_lambda"] == [1] and row["active_k"] == a - 2, (n, a, row))
    require(row["transported_lambda_first_part"] == max(n - 2, 0), (n, a, row))
    require(row["required_target_k"] == 5 - a, (n, a, row))
    return {
        "n": n,
        "a": a,
        "source_partition": [a, 1],
        "source_second_exponent_under_C002": a - 1,
        "source_value_is_conditional_on_C002": True,
        "active_lambda": [1],
        "active_k": a - 2,
        "transported_lambda": row["transported_lambda"],
        "required_target_k": row["required_target_k"],
        "required_target_size": n * n - a + 1,
        "target_partition": row["target_partition"],
        "target_fits_staircase": row["target_fits_staircase"],
        "is_conditional_obstruction": a >= 6,
    }


def collision(n):
    require(n >= 3, n)
    first = deficit(n, (2,))
    second = deficit(n, (1, 1))
    require(first == second, (n, first, second))
    require(sum(first) == n * (n - 1) // 2 - 2, (n, first))
    return {
        "n": n,
        "first_lambda": [2],
        "second_lambda": [1, 1],
        "common_transported_lambda": list(first),
        "common_size": sum(first),
        "inputs_distinct": True,
        "transport_is_injective": False,
        "transport_is_involution": False,
    }


def conditional_order(n):
    require(n >= 2, n)
    rows = [one_part(n, a) for a in range(3, 2 * n)]
    require(all(row["is_obstruction"] and row["required_target_k"] < 0 for row in rows), n)
    return {
        "n": n,
        "a_range": [3, 2 * n - 1],
        "records_checked": len(rows),
        "all_source_values_conditional_on_C002": True,
        "all_required_target_k_negative": True,
        "first_required_target_k": rows[0]["required_target_k"],
        "last_required_target_k": rows[-1]["required_target_k"],
    }


def distinct_counts(depth):
    counts = [0] * (depth + 1)
    counts[0] = 1
    for part in range(1, depth + 1):
        for size in range(depth, part - 1, -1):
            counts[size] += counts[size - part]
    return counts


def build(max_n=7):
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = []
    for n in range(1, max_n + 1):
        rows = [mate(n, mu) for mu in high_partitions(n)]
        require(len(rows) == sum(distinct_counts(2 * n - 1)), n)
        orders.append({
            "n": n,
            "high_partitions_checked": len(rows),
            "negative_target_k_records": sum(row["required_target_k"] < 0 for row in rows),
            "nonnegative_target_k_records": sum(row["required_target_k"] >= 0 for row in rows),
            "targets_fitting_staircase": sum(row["target_fits_staircase"] for row in rows),
            "nonnegative_k_but_unfit_targets": sum(row["required_target_k"] >= 0 and
                                                    not row["target_fits_staircase"] for row in rows),
            "all_high_active_lambdas_fit_ordinary_staircase": True,
        })
    records = [mate(n, mu) for n in range(1, max_n + 1) for mu in high_partitions(n)]
    high_lambda_rows = [high_lambda(n) for n in range(1, 101)]
    collisions = [collision(n) for n in range(3, 101)]
    endpoints = [one_part(n, a) for n in range(1, 101) for a in (0, 1)]
    depth_two = [one_part(n, 2) for n in range(2, 101)]
    conditional = [conditional_order(n) for n in range(2, 101)]
    predictions = [two_part(n, a) for a in (6, 7, 8)
                   for n in range((a + 3) // 2, 31)]
    require(all(row["is_unconditional_longest_string_obstruction"] for row in depth_two),
            "depth two")
    require(all(row["is_conditional_obstruction"] and row["required_target_k"] < 0
                for row in predictions), "two-part predictions")
    return {
        "metadata": {
            "witness_kind": "active-staircase-deficit-obstruction-round102-v1",
            "round": 102,
            "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "classical_Sylvester_bijection_claimed_as_new": False,
            "rotated_deficit_rearrangement_claimed_as_involution": False,
            "unconditional_depth_two_obstruction": True,
            "one_and_two_part_family_obstructions_conditional_on_C002": True,
            "C002_proved_or_disproved": False,
            "all_staircase_complements_or_other_involutions_excluded": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n, "formula_orders_through": 100,
                       "two_part_prediction_orders_through": 30},
        "general_formulas": {
            "high_lambda_fit": "r=|lambda|<n, lambda_i<=r-i+1<=n-i",
            "rotated_deficits": "sort_desc(i-lambda_{n-i}), i=1..n-1",
            "required_target_k": "k_circ=n+2r-alpha-lambda_circ_1",
            "required_target_size": "n^2-alpha",
            "one_part": "mu=(a): (lambda,k)=(empty,a), k_circ=1-a",
            "two_part": "mu=(a,1): (lambda,k)=((1),a-2), k_circ=5-a",
            "collision": "(2) and (1,1) have the same rearrangement for every n>=3",
        },
        "orders": orders,
        "high_records": records,
        "high_lambda_fit_certificates": high_lambda_rows,
        "deficit_collision_records": collisions,
        "one_part_endpoint_records": endpoints,
        "unconditional_depth_two_records": depth_two,
        "conditional_one_part_order_records": conditional,
        "new_two_part_prediction_records": predictions,
        "summary": {
            "orders_enumerated": [1, max_n],
            "high_partitions_checked": sum(row["high_partitions_checked"] for row in orders),
            "negative_target_k_records": sum(row["negative_target_k_records"] for row in orders),
            "nonnegative_target_k_records": sum(row["nonnegative_target_k_records"] for row in orders),
            "targets_fitting_staircase": sum(row["targets_fitting_staircase"] for row in orders),
            "nonnegative_k_but_unfit_targets": sum(row["nonnegative_k_but_unfit_targets"] for row in orders),
            "high_lambda_formula_orders": len(high_lambda_rows),
            "deficit_collision_orders": len(collisions),
            "one_part_endpoint_records": len(endpoints),
            "unconditional_depth_two_obstructions": len(depth_two),
            "conditional_one_part_orders": len(conditional),
            "conditional_one_part_records": sum(row["records_checked"] for row in conditional),
            "new_two_part_prediction_records": len(predictions),
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = json.loads(path.read_text(encoding="utf-8"))
    rebuilt = build(raw["generation"]["max_n"])
    require(raw == rebuilt, "independent reconstruction differs from witness")
    payload = path.read_bytes()
    summary = rebuilt["summary"]
    print(json.dumps({
        "status": "ok",
        "round": 102,
        "standard_library_only": True,
        "project_module_imported": False,
        "target_file_read": False,
        "high_partitions_checked": summary["high_partitions_checked"],
        "negative_target_k_records": summary["negative_target_k_records"],
        "targets_fitting_staircase": summary["targets_fitting_staircase"],
        "deficit_collision_orders": summary["deficit_collision_orders"],
        "unconditional_obstructions": summary["unconditional_depth_two_obstructions"],
        "new_two_part_prediction_records": summary["new_two_part_prediction_records"],
        "natural_area_partner_claimed": False,
        "bytes": len(payload),
        "sha256": hashlib.sha256(payload).hexdigest(),
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
