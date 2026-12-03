#!/usr/bin/env python3
"""Standard-library-only independent replay of the round-101 witness."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "见证" / "行运动" / "sylvester-active-mate-obstruction.json"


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


def mate(n, partition):
    require(sum(partition) < 2 * n and fitted(n, partition), (n, partition))
    size = sum(partition)
    a = alpha(partition)
    first = partition[0] if partition else 0
    require(a <= first, partition)
    lam, k = active_pair(partition)
    lambda_size = sum(lam)
    delta = n * n - size - a
    target_k = k + delta
    target_first = first + delta
    A = size + a - first
    triggered = (n - 1) ** 2 > A
    if triggered:
        require(target_first > 2 * n - 1, (n, partition))
    target = None
    if target_k >= 0:
        target = sylvester(odd_from_active(lam, target_k))
        require((target[0] if target else 0) == target_first, (n, partition, target))
        require(target[1:] == partition[1:], (n, partition, target))
        require(sum(target) == n * n - a, (n, partition, target))
        require(alpha(target) == n * n - a - 2 * lambda_size, (n, partition, target))
    target_fits = target is not None and fitted(n, target)
    if triggered:
        require(not target_fits, (n, partition, target))
    if n >= 4:
        require(triggered and not target_fits, (n, partition, target))
    return {
        "n": n,
        "partition": list(partition),
        "size": size,
        "alternating_sum": a,
        "first_part": first,
        "active_lambda": list(lam),
        "active_lambda_size": lambda_size,
        "active_k": k,
        "first_part_shift": delta,
        "required_target_k": target_k,
        "required_target_first_part": target_first,
        "size_bound_A": A,
        "bound_triggered": triggered,
        "target_partition": list(target) if target is not None else None,
        "target_size": sum(target) if target is not None else None,
        "target_alternating_sum": alpha(target) if target is not None else None,
        "target_fits_staircase": target_fits,
        "required_target_size": n * n - a,
        "high_alpha_value_conditional_on_C002": True,
        "active_lambda_preserved": True,
    }


def forced(n, depth):
    partition = () if depth == 0 else (1,)
    row = mate(n, partition)
    expected = n * n - depth
    require(row["required_target_first_part"] == expected, (n, depth, row))
    obstruction = n >= depth + 2
    require(obstruction == (not row["target_fits_staircase"]), (n, depth, row))
    return {
        "n": n,
        "depth": depth,
        "source_partition": list(partition),
        "source_second_exponent_forced_by_longest_string": depth,
        "source_value_is_conditional_on_C002": False,
        "required_same_lambda_target": row["target_partition"],
        "required_target_first_part": expected,
        "maximum_allowed_first_part": 2 * n - 1,
        "target_fits_staircase": row["target_fits_staircase"],
        "is_unconditional_obstruction": obstruction,
    }


def universal(n):
    require(n >= 4 and (n - 1) ** 2 > 2 * n - 1, n)
    return {
        "n": n,
        "alpha_at_most_first_part": True,
        "A_at_most_partition_size": True,
        "high_partition_size_at_most": 2 * n - 1,
        "order_bound_minus_one_squared": (n - 1) ** 2,
        "bound_exceeds_every_possible_A": True,
        "every_same_lambda_high_mate_leaves_staircase": True,
        "high_alpha_values_conditional_on_C002": True,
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
        if n >= 4:
            require(all(row["bound_triggered"] for row in rows), n)
            require(not any(row["target_fits_staircase"] for row in rows), n)
        orders.append({
            "n": n,
            "high_partitions_checked": len(rows),
            "same_lambda_targets_fitting_staircase": sum(row["target_fits_staircase"] for row in rows),
            "bound_triggered_records": sum(row["bound_triggered"] for row in rows),
            "negative_target_k_records": sum(row["required_target_k"] < 0 for row in rows),
            "all_high_terms_obstructed": n >= 4,
        })
    records = [mate(n, mu) for n in range(1, max_n + 1) for mu in high_partitions(n)]
    empty = [forced(n, 0) for n in range(2, 101)]
    depth_one = [forced(n, 1) for n in range(3, 101)]
    universal_rows = [universal(n) for n in range(4, 101)]
    return {
        "metadata": {
            "witness_kind": "sylvester-active-mate-obstruction-round101-v1",
            "round": 101,
            "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "classical_Sylvester_bijection_claimed_as_new": False,
            "unconditional_longest_string_obstructions": True,
            "universal_high_obstruction_conditional_on_C002": True,
            "C002_proved_or_disproved": False,
            "other_involutions_excluded": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n, "formula_orders_through": 100},
        "general_formulas": {
            "active_coordinates": "|mu|=2|lambda|+alpha, alpha=lambda_1+k",
            "first_part_shift": "Delta=n^2-|mu|-alpha(mu)",
            "required_target_first_part": "mu_1+Delta",
            "required_target_size": "n^2-alpha(mu)",
            "staircase_necessity": "(n-1)^2<=A, A=|mu|+alpha(mu)-mu_1",
            "universal_high_obstruction": "alpha<=mu_1 and (n-1)^2>2n-1 for n>=4",
        },
        "orders": orders,
        "high_records": records,
        "unconditional_empty_endpoint_records": empty,
        "unconditional_depth_one_records": depth_one,
        "universal_high_certificates": universal_rows,
        "summary": {
            "orders_enumerated": [1, max_n],
            "high_partitions_checked": sum(row["high_partitions_checked"] for row in orders),
            "same_lambda_targets_fitting_staircase": sum(row["same_lambda_targets_fitting_staircase"] for row in orders),
            "unconditional_empty_obstructions": len(empty),
            "unconditional_depth_one_obstructions": len(depth_one),
            "universal_high_formula_orders": len(universal_rows),
            "all_high_terms_obstructed_from_order": 4,
            "finite_low_order_fitting_exceptions_retained": True,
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
    print(json.dumps({
        "status": "ok",
        "round": 101,
        "standard_library_only": True,
        "project_module_imported": False,
        "target_file_read": False,
        "high_partitions_checked": rebuilt["summary"]["high_partitions_checked"],
        "unconditional_obstructions": (rebuilt["summary"]["unconditional_empty_obstructions"]
                                       + rebuilt["summary"]["unconditional_depth_one_obstructions"]),
        "all_high_terms_obstructed_from_order": 4,
        "natural_area_partner_claimed": False,
        "bytes": len(payload),
        "sha256": hashlib.sha256(payload).hexdigest(),
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
