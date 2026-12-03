#!/usr/bin/env python3
"""Independent standard-library replay of the round-105 witness.

No project module or saved target polynomial is imported.  Strict partitions,
staircase fitting, shallow targets, source fibers, and row-pair assignments are
reimplemented here.  The complete JSON is rebuilt deterministically.
"""

import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "见证" / "行运动" / "目标尾部亏量纤维.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def staircase(n):
    require(type(n) is int and n >= 1, n)
    return tuple(range(2 * n - 1, 0, -2))


def alpha(partition):
    return sum(part if index % 2 == 0 else -part
               for index, part in enumerate(partition))


def fits(n, partition):
    if len(partition) > n:
        return False
    if any(type(x) is not int or x <= 0 for x in partition):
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


def delete_rows(n, rows):
    require(len(rows) == len(set(rows)), rows)
    require(all(1 <= row <= n for row in rows), (n, rows))
    removed = set(rows)
    return tuple(part - (row in removed)
                 for row, part in enumerate(staircase(n), 1)
                 if part - (row in removed) > 0)


def tail_record(n, partition):
    require(fits(n, partition), (n, partition, "fit"))
    tail = partition[1:]
    first = partition[0] if partition else 0
    deficit = (n - 1) ** 2 - sum(tail)
    area = n * n - sum(partition)
    require(deficit >= 0, (n, partition, deficit))
    require(first == 2 * n - 1 - area + deficit,
            (n, partition, "first-part formula"))
    require(deficit <= area, (n, partition, "deficit window"))
    require(not tail or partition[0] > tail[0], (n, partition, "strictness"))
    return {"partition": list(partition), "size": sum(partition), "alpha": area,
            "tail": list(tail), "tail_deficit": deficit,
            "first_part_formula": 2 * n - 1 - area + deficit,
            "strict_first_tail_interface": True}


def direct_targets(n, area):
    full = staircase(n)
    found = []

    def visit(row, remaining, parts):
        if row == n:
            if remaining == 0:
                candidate = tuple(x for x in parts if x)
                if all(candidate[i] > candidate[i + 1]
                       for i in range(len(candidate) - 1)):
                    found.append(candidate)
            return
        for loss in range(min(area, remaining, full[row]) + 1):
            part = full[row] - loss
            if parts and parts[-1] <= part:
                continue
            visit(row + 1, remaining - loss, parts + [part])

    visit(0, area, [])
    require(len(found) == len(set(found)), (n, area, "duplicates"))
    return sorted(found, reverse=True)


def closed_targets(n, area):
    if area == 0:
        return [staircase(n)]
    if area == 1:
        return [delete_rows(n, (row,)) for row in range(1, n + 1)]
    require(n >= 2, (n, area))
    return [delete_rows(n, (left, right))
            for left in range(1, n + 1) for right in range(left + 1, n + 1)]


def shallow_certificate(n):
    rows = []
    for area in range(3):
        if n == 1 and area == 2:
            rows.append({"alpha": 2, "targets": [], "count": 0, "closed_count": 0,
                         "deficit_histogram": {}, "order_one_empty_fiber": True})
            continue
        direct = direct_targets(n, area)
        closed = closed_targets(n, area)
        require(direct == sorted(closed, reverse=True) and len(direct) == len(closed),
                (n, area, direct, closed))
        records = [tail_record(n, partition) for partition in closed]
        histogram = {}
        for record in records:
            key = record["tail_deficit"]
            histogram[key] = histogram.get(key, 0) + 1
        expected = ({0: 1} if area == 0 else {0: 1, 1: n - 1} if area == 1
                    else {1: n - 1, 2: (n - 1) * (n - 2) // 2})
        expected = {key: value for key, value in expected.items() if value}
        require(histogram == expected, (n, area, histogram, expected))
        count = [1, n, n * (n - 1) // 2][area]
        require(len(closed) == count, (n, area, len(closed), count))
        rows.append({"alpha": area, "targets": [list(x) for x in closed],
                     "count": count, "closed_count": count,
                     "deficit_histogram": {str(key): value for key, value in histogram.items()},
                     "order_one_empty_fiber": False})
    return {"n": n, "alpha_rows": rows,
            "target_counts_alpha_0_1_2": [row["count"] for row in rows],
            "all_direct_targets_equal_closed_lists": True}


def one_sources(n):
    return [(1,)] + [(b + 1, b) for b in range(1, n)]


def one_certificate(n):
    records = []
    for source in one_sources(n):
        require(fits(n, source) and sum(source) < 2 * n and alpha(source) == 1,
                (n, source))
        row = 1 if source == (1,) else source[1] + 1
        target = delete_rows(n, (row,))
        tail = tail_record(n, target)
        require(tail["alpha"] == 1 and tail["tail_deficit"] == (0 if row == 1 else 1),
                (n, source, tail))
        records.append({"source": list(source), "source_size": sum(source),
                        "deleted_row": row, "target": list(target),
                        "tail_deficit": tail["tail_deficit"],
                        "second_exponent_conditional_on_C002": n * n - sum(source)})
    require({tuple(row["target"]) for row in records} == set(closed_targets(n, 1)),
            (n, "not a bijection"))
    return {"n": n, "records": records, "source_count": n, "target_count": n,
            "is_explicit_fiber_bijection": True, "is_global_involution": False,
            "exponents_conditional_on_C002_and_symmetry": True}


def two_family_records(k):
    records = []
    if k == 1:
        records.append({"family": "singleton", "parameters": [], "partition": [2]})
    if k >= 2:
        records.append({"family": "two_part", "parameters": [k - 1],
                        "partition": [k + 1, k - 1]})
    if k >= 3:
        records.append({"family": "three_part", "parameters": [k - 1],
                        "partition": [k, k - 1, 1]})
    for b in range(1, (k - 3) // 2 + 1):
        a = k - 1 - b
        records.append({"family": "four_part", "parameters": [a, b],
                        "partition": [a + 1, a, b + 1, b]})
    require(len(records) == (k + 1) // 2, (k, len(records)))
    for row in records:
        partition = tuple(row["partition"])
        require(sum(partition) == 2 * k and alpha(partition) == 2, (k, partition))
    return records


def row_pair(family, k, parameters):
    if family == "singleton":
        require(k == 1 and not parameters, (family, k, parameters))
        return (1, 2)
    if family == "two_part":
        require(k >= 2 and parameters == [k - 1], (family, k, parameters))
        return (1, k + 1)
    if family == "three_part":
        require(k >= 3 and parameters == [k - 1], (family, k, parameters))
        return (2, k)
    require(family == "four_part", (family, k, parameters))
    a, b = parameters
    require(a >= b + 2 and b >= 1 and a + b == k - 1, (family, k, parameters))
    return (b + 2, a + 2)


def two_records(n):
    output = []
    for k in range(1, n):
        for item in two_family_records(k):
            source = tuple(item["partition"])
            require(fits(n, source) and sum(source) < 2 * n, (n, source))
            pair = row_pair(item["family"], k, item["parameters"])
            target = delete_rows(n, pair)
            tail = tail_record(n, target)
            require(tail["alpha"] == 2 and
                    tail["tail_deficit"] == (1 if pair[0] == 1 else 2),
                    (n, source, pair, tail))
            output.append({"family": item["family"], "parameters": item["parameters"],
                           "k": k, "source": list(source), "source_size": 2 * k,
                           "row_pair": list(pair), "target": list(target),
                           "tail_deficit": tail["tail_deficit"],
                           "second_exponent_conditional_on_C002": n * n - 2 * k})
    return output


def two_certificate(n, include_pairs=False):
    detailed = include_pairs or n <= 20
    records = two_records(n) if detailed else None
    pairs = [(left, right) for left in range(1, n + 1)
             for right in range(left + 1, n + 1)]
    image = ([tuple(row["row_pair"]) for row in records] if records is not None else
             [row_pair(item["family"], k, item["parameters"])
              for k in range(1, n) for item in two_family_records(k)])
    require(len(image) == len(set(image)) and set(image) <= set(pairs),
            (n, "injection"))
    residual = sorted(set(pairs) - set(image))
    require(len(image) == n * n // 4, (n, len(image)))
    require(len(residual) == (n - 1) ** 2 // 4, (n, len(residual)))
    if records is not None:
        require({tuple(row["target"]) for row in records} ==
                {delete_rows(n, pair) for pair in image}, (n, "targets"))
    if n >= 3:
        require((2, n) in residual, (n, "universal residual"))
    require({pair for pair in image if pair[0] == 1} ==
            {(1, right) for right in range(2, n + 1)}, (n, "first row"))
    result = {"n": n, "source_count": len(image), "target_capacity": len(pairs),
              "image_count": len(image), "residual_count": len(residual),
              "closed_source_count": "floor(n^2/4)",
              "closed_residual_count": "floor((n-1)^2/4)",
              "is_explicit_fiber_injection": True, "is_fiber_bijection": False,
              "all_first_row_pairs_are_in_image": True,
              "universal_residual_pair_for_n_at_least_3": [2, n] if n >= 3 else None,
              "exponents_conditional_on_C002_and_symmetry": True,
              "residual_exponents_not_determined": True}
    if include_pairs:
        result["image_pairs"] = [list(pair) for pair in sorted(image)]
        result["residual_pairs"] = [list(pair) for pair in residual]
    return result


def verify_order(n):
    shallow = shallow_certificate(n)
    one = one_certificate(n)
    high = fitted_high(n)
    actual_one = [mu for mu in high if alpha(mu) == 1]
    require(set(actual_one) == set(one_sources(n)), (n, "alpha one"))
    count_two = 0
    if n >= 2:
        closed_two = [tuple(row["source"]) for row in two_records(n)]
        actual_two = [mu for mu in high if alpha(mu) == 2]
        require(set(actual_two) == set(closed_two) and len(actual_two) == len(closed_two),
                (n, "alpha two"))
        count_two = len(closed_two)
    return {"n": n, "shallow_target_counts": shallow["target_counts_alpha_0_1_2"],
            "high_alpha_one_sources": len(actual_one), "high_alpha_two_sources": count_two,
            "depth_one_bijection_checked": True, "depth_two_injection_checked": n >= 2,
            "all_high_shallow_sources_match_closed_families": True}


def build(max_n=7):
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    shallow = [shallow_certificate(n) for n in range(1, max_n + 1)]
    one = [one_certificate(n) for n in range(1, 21)]
    two_detailed = [{"n": n, "records": two_records(n)} for n in range(2, 21)]
    two_orders = [two_certificate(n, n <= 20) for n in range(2, 101)]
    detailed_count = sum(len(row["records"]) for row in two_detailed)
    return {
        "metadata": {
            "witness_kind": "target-tail-deficit-fibers-round105-v1", "round": 105,
            "date": "2026-12-03", "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "tail_deficit_is_global_target_coordinate": True,
            "depth_one_bijection_is_global_involution": False,
            "depth_two_injection_is_forced_assignment": False,
            "source_exponents_conditional_on_C002": True, "C002_proved_or_disproved": False,
            "residual_area_two_exponents_determined": False,
            "global_path_partner_involution_constructed": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False},
        "generation": {"max_n": max_n, "fiber_records_through": 20,
                       "formula_orders_through": 100},
        "general_formulas": {
            "tail_deficit": "j=(n-1)^2-|tau|, tau=(nu_2,nu_3,...)",
            "first_part": "nu_1=2n-1-alpha+j",
            "necessary_window": "0<=j<=alpha, together with nu_1>tau_1",
            "target_counts": "alpha=0,1,2: 1,n,binomial(n,2)",
            "alpha_one_bijection": "(1)->row 1; (b+1,b)->row b+1",
            "alpha_two_injection": "(2)->(1,2); (k+1,k-1)->(1,k+1); (k,k-1,1)->(2,k); (a+1,a,b+1,b)->(b+2,a+2)",
            "source_capacity": "floor(n^2/4)",
            "residual_capacity": "binomial(n,2)-floor(n^2/4)=floor((n-1)^2/4)"},
        "orders": orders, "shallow_classifications": shallow,
        "depth_one_certificates": one, "depth_two_detailed_orders": two_detailed,
        "depth_two_order_certificates": two_orders,
        "summary": {"orders_enumerated": [1, max_n],
                    "shallow_targets_checked": sum(sum(row["shallow_target_counts"]) for row in orders),
                    "depth_one_bijections_checked": len(one),
                    "depth_one_source_records": sum(row["source_count"] for row in one),
                    "depth_two_detailed_source_records": detailed_count,
                    "depth_two_formula_orders": len(two_orders),
                    "depth_two_injections_checked": len(two_orders),
                    "universal_residual_pair": [2, "n"],
                    "natural_area_partner_constructed": False, "original_problem_solved": False}}


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = json.loads(path.read_text(encoding="utf-8"))
    rebuilt = build(raw.get("generation", {}).get("max_n"))
    require(raw == rebuilt, "witness differs from independent reconstruction")
    print(json.dumps({"status": "ok", "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                      "shallow_targets_checked": raw["summary"]["shallow_targets_checked"],
                      "depth_one_source_records": raw["summary"]["depth_one_source_records"],
                      "depth_two_detailed_source_records": raw["summary"]["depth_two_detailed_source_records"],
                      "project_module_imported": False, "target_file_read": False},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
