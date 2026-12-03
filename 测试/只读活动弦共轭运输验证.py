#!/usr/bin/env python3
"""Standard-library-only independent replay of the round-103 witness."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "见证" / "行运动" / "活动弦共轭运输.json"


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
    result = tuple(sum(part >= column for part in partition)
                   for column in range(1, (partition[0] if partition else 0) + 1))
    require(sum(result) == sum(partition), (partition, result))
    return result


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
    lam, k = active_pair(partition)
    transported = conjugate(lam)
    r = sum(lam)
    lambda_first = lam[0] if lam else 0
    ell = transported[0] if transported else 0
    require(ell == len(lam) and conjugate(transported) == lam, (partition, lam))
    require(r < n, (n, partition, lam, r))
    target_k = n * n - size - ell
    lower_bound = (n - 1) * (n - 2)
    if n >= 2:
        require(target_k >= lower_bound >= 0, (n, partition, target_k))
    else:
        require(target_k >= 0, (n, partition, target_k))
    theta = odd_from_active(transported, target_k)
    target = sylvester(theta)
    target_alpha = n * n - size
    require(sum(target) == n * n - a and alpha(target) == target_alpha,
            (n, partition, target))
    target_fits = fitted(n, target)
    bound_value = size
    bound_satisfied = bound_value >= (n - 1) ** 2
    if target_fits:
        require(bound_satisfied, (n, partition, target))
    if n >= 4:
        require(not bound_satisfied and not target_fits, (n, partition, target))
    return {
        "n": n,
        "partition": list(partition),
        "size": size,
        "alternating_sum": a,
        "active_lambda": list(lam),
        "active_lambda_size": r,
        "active_lambda_length": len(lam),
        "active_lambda_first_part": lambda_first,
        "active_k": k,
        "conjugate_lambda": list(transported),
        "conjugate_lambda_size": sum(transported),
        "conjugate_first_part": ell,
        "conjugate_is_involution": True,
        "required_target_k": target_k,
        "target_k_general_lower_bound": lower_bound,
        "target_k_is_nonnegative": target_k >= 0,
        "target_partition": list(target),
        "target_size": sum(target),
        "target_alternating_sum": alpha(target),
        "target_fits_staircase": target_fits,
        "required_target_size": n * n - a,
        "staircase_bound_value_h": bound_value,
        "staircase_bound_threshold": (n - 1) ** 2,
        "staircase_necessary_bound_satisfied": bound_satisfied,
        "source_high_alpha_value_conditional_on_C002": True,
    }


def one_part(n, a):
    require(type(a) is int and 0 <= a < 2 * n, (n, a))
    source = () if a == 0 else (a,)
    source_theta = odd_from_active((), a)
    require(sylvester(source_theta) == source, (n, a, source_theta))
    target_k = n * n - a
    target = () if target_k == 0 else (target_k,)
    threshold = (n - 1) ** 2
    target_fits = target_k <= 2 * n - 1
    if n <= 7:
        algorithm_target = sylvester(odd_from_active((), target_k))
        require(algorithm_target == target, (n, a, algorithm_target, target))
        require(fitted(n, target) == target_fits, (n, a, target))
        row = mate(n, source)
        require(row["target_partition"] == list(target) and
                row["required_target_k"] == target_k and
                row["target_fits_staircase"] == target_fits, (n, a, row))
    require(target_fits == (a >= threshold), (n, a, target, target_fits))
    return {
        "n": n,
        "a": a,
        "source_partition": list(source),
        "source_second_exponent": a,
        "source_value_is_conditional_on_C002": a >= 3,
        "active_lambda": [],
        "active_k": a,
        "conjugate_lambda": [],
        "required_target_k": target_k,
        "target_partition": list(target),
        "target_size": sum(target),
        "target_alternating_sum": alpha(target),
        "fitting_threshold_a": threshold,
        "target_fits_staircase": target_fits,
        "is_unconditional_longest_string_obstruction":
            (a == 0 and n >= 2) or (a in (1, 2) and n >= 3),
    }


def one_part_order(n):
    rows = [one_part(n, a) for a in range(2 * n)]
    fitting_values = [row["a"] for row in rows if row["target_fits_staircase"]]
    return {
        "n": n,
        "records_checked": len(rows),
        "a_range": [0, 2 * n - 1],
        "target_formula": "(n^2-a), omitting the zero part",
        "fitting_threshold_a": (n - 1) ** 2,
        "fitting_a_values": fitting_values,
        "all_targets_match_closed_formula": True,
        "all_fitting_decisions_match_threshold": True,
        "fitting_requires_order_at_most_three": not fitting_values or n <= 3,
    }


def two_part(n, a, m):
    require(m >= 1 and a > m and a + m < 2 * n, (n, a, m))
    source = (a, m)
    source_lambda = (1,) * m
    source_k = a - m - 1
    source_theta = odd_from_active(source_lambda, source_k)
    require(source_theta == (2 * m + 1,) + (1,) * source_k, (n, a, m))
    require(sylvester(source_theta) == source, (n, a, m, source_theta))
    transported = conjugate(source_lambda)
    require(transported == (m,), (n, a, m, transported))
    target_k = n * n - a - 2 * m
    lower_bound = (n - 1) * (n - 2)
    require(target_k >= lower_bound >= 0, (n, a, m, target_k))
    target_theta = odd_from_active(transported, target_k)
    require(target_theta == (3,) * m + (1,) * target_k, (n, a, m))
    target = sylvester(target_theta)
    expected = tuple(part for part in (n * n - a - m + 1, m, m - 1) if part)
    require(target == expected, (n, a, m, target, expected))
    require(sum(target) == n * n - (a - m) and alpha(target) == n * n - a - m,
            (n, a, m, target))
    target_fits = fitted(n, target)
    threshold = (n - 1) ** 2 - m + 1
    require(target_fits == (a >= threshold), (n, a, m, target, target_fits))
    require(m <= n - 1 and (m < 2 or n >= 3), (n, a, m))
    if target_fits:
        require(n in (2, 3), (n, a, m, target))
    if n <= 7:
        row = mate(n, source)
        require(row["target_partition"] == list(target) and
                row["required_target_k"] == target_k and
                row["target_fits_staircase"] == target_fits, (n, a, m, row))
    return {
        "n": n,
        "a": a,
        "m": m,
        "source_partition": list(source),
        "source_second_exponent_under_C002": a - m,
        "source_value_is_conditional_on_C002": True,
        "active_lambda": list(source_lambda),
        "active_k": source_k,
        "source_odd_partition": list(source_theta),
        "conjugate_lambda": list(transported),
        "required_target_k": target_k,
        "target_odd_part_non_one_multiplicity": m,
        "target_partition": list(target),
        "target_size": sum(target),
        "target_alternating_sum": alpha(target),
        "fitting_threshold_a": threshold,
        "target_fits_staircase": target_fits,
        "tail_rows_fit_automatically": True,
        "fitting_possible_only_at_orders_two_and_three": True,
    }


def nonnegative(n):
    require(n >= 2, n)
    return {
        "n": n,
        "high_size_at_most": 2 * n - 1,
        "active_lambda_size_strictly_less_than_n": True,
        "transported_first_part_at_most_active_size": True,
        "transported_first_part_at_most": n - 1,
        "target_k_formula": "n^2-h-L, L=(lambda_circ)_1",
        "target_alpha_formula": "n^2-h",
        "target_k_lower_bound": (n - 1) * (n - 2),
        "all_high_target_k_nonnegative": True,
        "applies_to_every_size_preserving_active_reallocation": True,
    }


def universal(n):
    require(n >= 4, n)
    require((n - 1) ** 2 > 2 * n - 1, n)
    return {
        "n": n,
        "target_alternating_sum_formula": "n^2-h",
        "strict_partition_alternating_sum_at_most_first_part": True,
        "fitting_requires": "h >= (n-1)^2",
        "high_h_at_most": 2 * n - 1,
        "threshold": (n - 1) ** 2,
        "threshold_exceeds_high_upper_bound": True,
        "every_high_conjugate_target_leaves_staircase": True,
        "every_size_preserving_active_reallocation_leaves_staircase": True,
        "source_high_alpha_values_conditional_on_C002": True,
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
        require(all(row["target_k_is_nonnegative"] for row in rows), n)
        if n >= 4:
            require(not any(row["target_fits_staircase"] for row in rows), n)
        orders.append({
            "n": n,
            "high_partitions_checked": len(rows),
            "negative_target_k_records": sum(row["required_target_k"] < 0 for row in rows),
            "nonnegative_target_k_records": sum(row["required_target_k"] >= 0 for row in rows),
            "targets_fitting_staircase": sum(row["target_fits_staircase"] for row in rows),
            "necessary_bound_satisfied_records":
                sum(row["staircase_necessary_bound_satisfied"] for row in rows),
            "bound_satisfied_but_unfit_records":
                sum(row["staircase_necessary_bound_satisfied"] and
                    not row["target_fits_staircase"] for row in rows),
            "all_high_target_k_nonnegative": True,
            "all_high_terms_obstructed": n >= 4,
        })
    records = [mate(n, mu) for n in range(1, max_n + 1) for mu in high_partitions(n)]
    nonnegative_rows = [nonnegative(n) for n in range(2, 101)]
    universal_rows = [universal(n) for n in range(4, 101)]
    one_part_orders = [one_part_order(n) for n in range(1, 101)]
    unconditional = ([one_part(n, 0) for n in range(2, 101)] +
                     [one_part(n, a) for a in (1, 2) for n in range(3, 101)])
    require(all(row["is_unconditional_longest_string_obstruction"] and
                not row["target_fits_staircase"] for row in unconditional), "unconditional")
    two_part_rows = [two_part(n, a, m)
                     for n in range(2, 21) for m in range(1, n)
                     for a in range(m + 1, 2 * n - m)]
    require(all(row["required_target_k"] >= 0 for row in two_part_rows), "two-part k")
    require(sum(row["target_fits_staircase"] for row in two_part_rows) == 3, "two-part fits")
    result = {
        "metadata": {
            "witness_kind": "active-conjugate-transport-obstruction-round103-v1",
            "round": 103,
            "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "classical_Sylvester_bijection_claimed_as_new": False,
            "ordinary_conjugation_claimed_as_new": False,
            "active_conjugation_is_involution": True,
            "all_size_preserving_active_reallocations_obstructed_from_order_4_conditional_on_C002": True,
            "global_path_partner_involution_constructed": False,
            "unconditional_longest_string_obstructions": True,
            "universal_high_obstruction_conditional_on_C002": True,
            "C002_proved_or_disproved": False,
            "other_active_reallocations_or_coordinates_excluded": False,
            "necessary_staircase_bound_claimed_globally_sufficient": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n, "formula_orders_through": 100,
                       "two_part_prediction_orders_through": 20},
        "general_formulas": {
            "active_coordinates": "h=2r+alpha, alpha=lambda_1+k",
            "size_preserving_transport": "|lambda_circ|=r, L=lambda_circ_1, k_circ=n^2-h-L, alpha(nu)=n^2-h",
            "size_preserving_nonnegative_and_staircase_obstruction": "L<=r<n; k_circ >= (n-1)(n-2); fit requires h >= (n-1)^2",
            "conjugate": "lambda_circ=lambda', |lambda_circ|=r, lambda_circ_1=ell(lambda)",
            "required_target_k": "k_circ=n^2-h-ell=n^2-alpha-2r-ell",
            "target_alpha": "alpha(nu)=n^2-h",
            "target_size": "|nu|=n^2-alpha",
            "nonnegative_high_k": "k_circ >= n^2-(2n-1)-(n-1)=(n-1)(n-2)",
            "staircase_necessity": "h >= (n-1)^2",
            "one_part": "mu=(a): nu=(n^2-a), fit iff a >= (n-1)^2",
            "two_part": "mu=(a,m): lambda=(1^m), k=a-m-1, k_circ=n^2-a-2m",
            "two_part_target": "nu=(n^2-a-m+1,m,m-1), zero parts omitted",
            "two_part_fit": "fit iff a >= (n-1)^2-m+1; fitting only at n=2,3",
        },
        "orders": orders,
        "high_records": records,
        "nonnegative_high_certificates": nonnegative_rows,
        "universal_high_certificates": universal_rows,
        "one_part_order_certificates": one_part_orders,
        "unconditional_longest_string_records": unconditional,
        "two_part_prediction_records": two_part_rows,
        "summary": {
            "orders_enumerated": [1, max_n],
            "high_partitions_checked": sum(row["high_partitions_checked"] for row in orders),
            "negative_target_k_records": sum(row["negative_target_k_records"] for row in orders),
            "nonnegative_target_k_records": sum(row["nonnegative_target_k_records"] for row in orders),
            "targets_fitting_staircase": sum(row["targets_fitting_staircase"] for row in orders),
            "low_order_fitting_counts": [row["targets_fitting_staircase"] for row in orders[:3]],
            "bound_satisfied_but_unfit_records":
                sum(row["bound_satisfied_but_unfit_records"] for row in orders),
            "nonnegative_high_formula_orders": len(nonnegative_rows),
            "universal_high_formula_orders": len(universal_rows),
            "one_part_formula_orders": len(one_part_orders),
            "unconditional_longest_string_obstructions": len(unconditional),
            "new_two_part_prediction_records": len(two_part_rows),
            "two_part_low_order_fitting_records":
                sum(row["target_fits_staircase"] for row in two_part_rows),
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }
    return result


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = json.loads(path.read_text(encoding="utf-8"))
    rebuilt = build(raw["generation"]["max_n"])
    require(raw == rebuilt, "independent reconstruction differs from witness")
    payload = path.read_bytes()
    summary = rebuilt["summary"]
    print(json.dumps({
        "status": "ok",
        "round": 103,
        "standard_library_only": True,
        "project_module_imported": False,
        "target_file_read": False,
        "high_partitions_checked": summary["high_partitions_checked"],
        "negative_target_k_records": summary["negative_target_k_records"],
        "targets_fitting_staircase": summary["targets_fitting_staircase"],
        "bound_satisfied_but_unfit_records": summary["bound_satisfied_but_unfit_records"],
        "unconditional_obstructions": summary["unconditional_longest_string_obstructions"],
        "new_two_part_prediction_records": summary["new_two_part_prediction_records"],
        "natural_area_partner_claimed": False,
        "bytes": len(payload),
        "sha256": hashlib.sha256(payload).hexdigest(),
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
