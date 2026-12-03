#!/usr/bin/env python3
"""Standard-library-only independent replay of the round-104 witness."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "见证" / "行运动" / "活动弦楼梯次运输.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def partitions(size):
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
    return tuple(sorted([2 * part + 1 for part in conjugate(lam)] + [1] * k,
                        reverse=True))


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
    require(sum(result) == sum(theta) and alpha(result) == len(theta), (theta, result))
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


def high_partitions(n):
    return [mu for mu in fitted_partitions(n) if sum(mu) < 2 * n]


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


def window(n, a, d):
    return 0 <= d < n and (n - 1) ** 2 - d * d <= a <= n * n - d * (d + 2)


def degrees(n, a):
    return [d for d in range(n) if window(n, a, d)]


def band_degrees(n, a):
    if n == 1:
        return [0]
    if n == 2:
        return [[1], [0, 1], [0], [0]][a]
    if n == 3:
        return [[2], [2], [], [1], [0, 1], [0, 1]][a]
    if a <= 1:
        return [n - 1]
    if a <= 2 * n - 4:
        return []
    return [n - 2]


def transport(n, a, d, check=False):
    N = n * n
    k = N - a - d * (d + 2)
    target = None
    fit = False
    if k >= 0:
        target = tuple(x for x in [N - a - d * d, *range(2 * d - 1, 0, -2)] if x)
        fit = fitted(n, target)
        require(fit == window(n, a, d), (n, a, d, target, fit))
        require(sum(target) == N - a and alpha(target) == N - a - d * (d + 1),
                (n, a, d, target))
        if check:
            theta = odd_from_active(tuple(range(d, 0, -1)), k)
            require(sylvester(theta) == target, (n, a, d, theta, target))
    else:
        require(not window(n, a, d), (n, a, d))
    return {
        "degree": d,
        "output_lambda": list(range(d, 0, -1)),
        "output_lambda_size": d * (d + 1) // 2,
        "required_target_k": k,
        "target_k_is_nonnegative": k >= 0,
        "target_alternating_sum": N - a - d * (d + 1),
        "target_partition": None if target is None else list(target),
        "target_size": None if target is None else sum(target),
        "required_target_size": N - a,
        "target_fits_staircase": fit,
        "closed_fitting_window": window(n, a, d),
        "sylvester_algorithm_cross_checked": bool(check and k >= 0),
    }


def high_record(n, mu):
    require(fitted(n, mu) and sum(mu) < 2 * n, (n, mu))
    h = sum(mu)
    a = alpha(mu)
    lam, k = active_pair(mu)
    r = sum(lam)
    require(h == 2 * r + a and a == (lam[0] if lam else 0) + k, (n, mu))
    rows = [transport(n, a, d, True) for d in range(n)]
    good = [row["degree"] for row in rows if row["target_fits_staircase"]]
    require(good == band_degrees(n, a), (n, mu, good))
    for row in rows:
        row["size_potential_delta"] = row["output_lambda_size"] - r
        require(row["required_target_k"] ==
                n * n - h - 2 * row["size_potential_delta"] - row["degree"],
                (n, mu, row))
    return {
        "n": n, "partition": list(mu), "size": h, "alternating_sum": a,
        "active_lambda": list(lam), "active_lambda_size": r, "active_k": k,
        "assignments": rows, "feasible_degrees": good,
        "source_high_alpha_value_conditional_on_C002": True,
    }


def fiber_size(n, a):
    if a == 0:
        return 1
    if a == 1:
        return n
    if n >= 3 and a == 2 * n - 3:
        return 2
    if a in (2 * n - 2, 2 * n - 1):
        return 1
    return 0


def band_certificate(n):
    lists = []
    for a in range(2 * n):
        require(degrees(n, a) == band_degrees(n, a), (n, a))
        lists.append(degrees(n, a))
    count = sum(fiber_size(n, a) * len(ds) for a, ds in enumerate(lists))
    require(count == {1: 2, 2: 7, 3: 10}.get(n, n + 5), (n, count))
    return {"n": n, "degree_lists_by_alpha": lists,
            "feasible_source_degree_pairs": count,
            "closed_band_law_matches_window": True}


def depth_certificate(n):
    require(n >= 3 and degrees(n, 2) == [], n)
    return {"n": n, "source_partition": [2], "source_second_exponent": 2,
            "source_value_from_unique_longest_string": True, "conditional_on_C002": False,
            "feasible_degrees": [], "every_source_dependent_staircase_degree_fails": True}


def collision_certificate(n):
    sources = [(1,)] + [(b + 1, b) for b in range(1, n)]
    require(all(alpha(mu) == 1 and sum(mu) < 2 * n and fitted(n, mu) for mu in sources), n)
    row = transport(n, 1, n - 1, n <= 20)
    target = tuple([2 * n - 2, *range(2 * n - 3, 0, -2)])
    require(tuple(row["target_partition"]) == target and row["required_target_k"] == 0, n)
    return {"n": n, "source_partitions": [list(mu) for mu in sources],
            "source_count": n, "common_alternating_sum": 1,
            "unique_feasible_degree": n - 1, "common_target_partition": list(target),
            "common_target_size": n * n - 1,
            "all_source_values_conditional_on_C002_except_one_part": True,
            "injectivity_obstruction_conditional_on_C002": True,
            "collision_multiplicity": n}


def two_part(n, a, b):
    mu = (a, b)
    require(a > b >= 1 and a + b < 2 * n and fitted(n, mu), (n, a, b))
    ds = degrees(n, a - b)
    require(ds == band_degrees(n, a - b), (n, a, b))
    if n >= 4:
        if a == b + 1:
            kind = "consecutive_alpha_one_collision"
            require(ds == [n - 1], (n, a, b))
        elif (a, b) == (2 * n - 2, 1):
            kind = "exceptional_high_two_part"
            require(ds == [n - 2], (n, a, b))
        else:
            kind = "no_fitting_staircase_degree"
            require(ds == [], (n, a, b))
    else:
        kind = "low_order_exception_listed_by_band_certificate"
    return {"n": n, "a": a, "b": b, "source_partition": [a, b],
            "source_size": a + b, "alternating_sum": a - b,
            "prediction_class": kind, "feasible_degrees": ds,
            "feasible_targets": [transport(n, a - b, d, True) for d in ds],
            "source_high_alpha_value_conditional_on_C002": True}


def two_part_order(n):
    common = transport(n, 1, n - 1)
    special = transport(n, 2 * n - 3, n - 2)
    target = tuple([2 * n - 1, *range(2 * n - 5, 0, -2)])
    require(tuple(special["target_partition"]) == target and special["required_target_k"] == 3, n)
    return {"n": n, "consecutive_source_count": n - 1,
            "consecutive_common_target": common["target_partition"],
            "exceptional_source": [2 * n - 2, 1], "exceptional_target": list(target),
            "exceptional_target_k": 3,
            "all_other_two_part_sources_have_no_fitting_degree": True,
            "feasible_two_part_source_degree_pairs": n, "prediction_classes": 2}


def order_summary(n):
    records = [high_record(n, mu) for mu in high_partitions(n)]
    fits = sum(len(row["feasible_degrees"]) for row in records)
    require(fits == {1: 2, 2: 7, 3: 10}.get(n, n + 5), (n, fits))
    return {"n": n, "high_partitions_checked": len(records),
            "source_degree_assignments_checked": sum(len(row["assignments"]) for row in records),
            "negative_target_k_records": sum(not x["target_k_is_nonnegative"]
                                             for row in records for x in row["assignments"]),
            "feasible_source_degree_pairs": fits,
            "all_sylvester_targets_cross_checked_for_nonnegative_k": True,
            "all_feasible_degrees_match_closed_bands": True}


def rebuild(max_n=7):
    orders = [order_summary(n) for n in range(1, max_n + 1)]
    records = [high_record(n, mu) for n in range(1, max_n + 1) for mu in high_partitions(n)]
    bands = [band_certificate(n) for n in range(1, 101)]
    depth = [depth_certificate(n) for n in range(3, 101)]
    collisions = [collision_certificate(n) for n in range(3, 101)]
    two_orders = [two_part_order(n) for n in range(4, 101)]
    two = [two_part(n, a, b) for n in range(2, 21) for b in range(1, n)
           for a in range(b + 1, 2 * n - b)]
    two_fits = sum(len(row["feasible_targets"]) for row in two)
    require(two_fits == 209, two_fits)
    return {
        "metadata": {
            "witness_kind": "active-staircase-degree-transport-round104-v1", "round": 104,
            "date": "2026-12-03", "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "classical_Sylvester_bijection_claimed_as_new": False,
            "staircase_degree_may_depend_on_complete_source": True,
            "variable_size_active_reallocation_included": True,
            "unconditional_depth_two_obstruction": True,
            "alpha_one_collision_conditional_on_C002": True,
            "C002_proved_or_disproved": False, "non_staircase_output_shapes_excluded": False,
            "other_coordinates_or_global_mechanisms_excluded": False,
            "global_path_partner_involution_constructed": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "generation": {"max_n": max_n, "formula_orders_through": 100,
                       "two_part_prediction_orders_through": 20},
        "general_formulas": {
            "active_coordinates": "h=2r+alpha, alpha=lambda_1+k",
            "variable_size": "rho=|lambda_circ|, Delta=rho-r, A=lambda_circ_1",
            "forced_k": "k_circ=N-alpha-2rho-A=N-h-2Delta-A",
            "forced_target_alpha": "alpha(nu)=N-alpha-2rho=N-h-2Delta",
            "staircase_output": "lambda_circ=(d,d-1,...,1), rho=d(d+1)/2, A=d",
            "staircase_k": "k_circ=N-alpha-d(d+2)",
            "staircase_target": "nu=(N-alpha-d^2,2d-1,2d-3,...,1), zero parts omitted",
            "fitting_window": "0<=d<=n-1 and (n-1)^2-d^2 <= alpha <= N-d(d+2)",
            "bands_n_at_least_4": "alpha=0,1: d=n-1; 2<=alpha<=2n-4: none; alpha>=2n-3: d=n-2",
            "alpha_one_sources": "(1),(2,1),...,(n,n-1); n sources, one common target",
            "two_part_consecutive": "(b+1,b), 1<=b<n: target=(2n-2,2n-3,2n-5,...,1)",
            "two_part_exceptional": "(2n-2,1): target=(2n-1,2n-5,2n-7,...,1), k_circ=3",
        },
        "orders": orders, "high_records": records, "band_certificates": bands,
        "unconditional_depth_two_certificates": depth,
        "conditional_alpha_one_collision_certificates": collisions,
        "two_part_order_certificates": two_orders, "two_part_prediction_records": two,
        "summary": {
            "orders_enumerated": [1, max_n],
            "high_partitions_checked": sum(x["high_partitions_checked"] for x in orders),
            "source_degree_assignments_checked": sum(x["source_degree_assignments_checked"] for x in orders),
            "negative_target_k_records": sum(x["negative_target_k_records"] for x in orders),
            "feasible_source_degree_pairs": sum(x["feasible_source_degree_pairs"] for x in orders),
            "low_order_feasible_counts": [x["feasible_source_degree_pairs"] for x in orders[:3]],
            "band_formula_orders": len(bands), "unconditional_depth_two_obstructions": len(depth),
            "conditional_alpha_one_collision_orders": len(collisions),
            "new_two_part_prediction_records": len(two),
            "new_two_part_feasible_source_degree_pairs": two_fits,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
    }


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = json.loads(path.read_text(encoding="utf-8"))
    expected = rebuild(raw["generation"]["max_n"])
    require(raw == expected, "independent reconstruction differs from witness")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    print(json.dumps({"status": "ok", "sha256": digest,
                      "bytes": path.stat().st_size,
                      **expected["summary"], "project_module_imported": False,
                      "target_file_read": False, "solver_used": False},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
