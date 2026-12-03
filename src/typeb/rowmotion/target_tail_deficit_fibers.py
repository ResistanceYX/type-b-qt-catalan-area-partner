#!/usr/bin/env python3
"""Round 105: target-tail deficit coordinates and shallow fiber separation.

Write a fitted strict target as nu=(nu_1,tau), with tau fitted in delta_{n-1}.
Its tail deficit is j=(n-1)^2-|tau|.  If |nu|=n^2-alpha, then
nu_1=2n-1-alpha+j, so j<=alpha is necessary and nu_1>tau_1 must be retained.
For alpha=0,1,2 this classifies every target: the counts are 1,n,binomial(n,2).
The alpha-one sources have an explicit row-deletion bijection to these targets.
The alpha-two sources inject into double-corner row pairs by
(2)->(1,2), (k+1,k-1)->(1,k+1), (k,k-1,1)->(2,k), and
(a+1,a,b+1,b)->(b+2,a+2).  The unused pairs have closed count
floor((n-1)^2/4).  These are unconditional combinatorial fiber constructions.
Only the second-exponent assignments use C002 and q,t symmetry.  No saved target
is read, no solver is used, and no global involution or natural area partner is
claimed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import area_two_conditional_spectrum as ats
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import sylvester_active_mate_obstruction as sam

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "目标尾部亏量纤维.json"


class VerificationError(ValueError):
    """A tail-deficit, shallow-fiber, row-pair, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_target(n: int, partition: Partition) -> None:
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    require(gsp.elo.shifted_cells(partition) <= gsp.transformed_triangle(n),
            (n, partition, "target does not fit"))


def delete_rows(n: int, rows: tuple[int, ...]) -> Partition:
    """Delete one terminal cell in each specified distinct staircase row."""
    validate_order(n)
    require(isinstance(rows, tuple) and len(rows) == len(set(rows)), rows)
    require(all(type(row) is int and 1 <= row <= n for row in rows), (n, rows))
    deleted = set(rows)
    return tuple(part - (row in deleted)
                 for row, part in enumerate(gsp.staircase(n), 1)
                 if part - (row in deleted) > 0)


def tail_deficit_record(n: int, partition: Partition) -> dict:
    """Return the full-target tail coordinate; strictness is checked separately."""
    validate_target(n, partition)
    m = n - 1
    tail = partition[1:]
    first = partition[0] if partition else 0
    deficit = m * m - sum(tail)
    alpha = n * n - sum(partition)
    require(deficit >= 0, (n, partition, deficit, "negative tail deficit"))
    require(first == 2 * n - 1 - alpha + deficit,
            (n, partition, alpha, deficit, "first-part formula"))
    require(deficit <= alpha, (n, partition, alpha, deficit, "deficit window"))
    require(not tail or partition[0] > tail[0],
            (n, partition, "strict first/tail interface"))
    return {
        "partition": list(partition),
        "size": sum(partition),
        "alpha": alpha,
        "tail": list(tail),
        "tail_deficit": deficit,
        "first_part_formula": 2 * n - 1 - alpha + deficit,
        "strict_first_tail_interface": True,
    }


def near_staircase_targets(n: int, alpha: int) -> list[Partition]:
    """Direct finite enumeration by row deletions, independent of closed lists."""
    validate_order(n)
    require(type(alpha) is int and 0 <= alpha <= 2, (n, alpha))
    full = gsp.staircase(n)
    found: list[Partition] = []

    def visit(row: int, remaining: int, parts: list[int]) -> None:
        if row == n:
            if remaining == 0:
                candidate = tuple(part for part in parts if part)
                if all(candidate[i] > candidate[i + 1]
                       for i in range(len(candidate) - 1)):
                    found.append(candidate)
            return
        original = full[row]
        for loss in range(min(alpha, remaining, original) + 1):
            part = original - loss
            if parts and parts[-1] <= part:
                continue
            visit(row + 1, remaining - loss, parts + [part])

    visit(0, alpha, [])
    require(all(sum(partition) == n * n - alpha for partition in found),
            (n, alpha, "enumerated target size"))
    require(len(found) == len(set(found)), (n, alpha, "duplicate enumeration"))
    return sorted(found, reverse=True)


def closed_shallow_targets(n: int, alpha: int) -> list[Partition]:
    validate_order(n)
    require(type(alpha) is int and 0 <= alpha <= 2, (n, alpha))
    if alpha == 0:
        return [gsp.staircase(n)]
    if alpha == 1:
        return [delete_rows(n, (row,)) for row in range(1, n + 1)]
    require(n >= 2, (n, alpha, "no area-two target at order one"))
    return [delete_rows(n, (left, right))
            for left in range(1, n + 1) for right in range(left + 1, n + 1)]


def shallow_classification_certificate(n: int) -> dict:
    validate_order(n)
    expected_counts = [1, n, n * (n - 1) // 2]
    rows = []
    for alpha in range(3):
        if n == 1 and alpha == 2:
            rows.append({"alpha": alpha, "targets": [], "count": 0,
                         "closed_count": 0, "deficit_histogram": {},
                         "order_one_empty_fiber": True})
            continue
        direct = near_staircase_targets(n, alpha)
        closed = closed_shallow_targets(n, alpha)
        require(set(direct) == set(closed) and len(direct) == len(closed),
                (n, alpha, direct, closed, "shallow classification"))
        records = [tail_deficit_record(n, partition) for partition in closed]
        histogram: dict[int, int] = {}
        for record in records:
            histogram[record["tail_deficit"]] = histogram.get(record["tail_deficit"], 0) + 1
        expected_histogram = ({0: 1} if alpha == 0 else
                              {0: 1, 1: n - 1} if alpha == 1 else
                              {1: n - 1, 2: (n - 1) * (n - 2) // 2})
        expected_histogram = {key: value for key, value in expected_histogram.items() if value}
        require(histogram == expected_histogram,
                (n, alpha, histogram, expected_histogram, "deficit histogram"))
        require(len(closed) == expected_counts[alpha], (n, alpha, len(closed)))
        rows.append({"alpha": alpha, "targets": [list(x) for x in closed],
                     "count": len(closed), "closed_count": expected_counts[alpha],
                     "deficit_histogram": {str(key): value for key, value in histogram.items()},
                     "order_one_empty_fiber": False})
    return {"n": n, "alpha_rows": rows,
            "target_counts_alpha_0_1_2": [row["count"] for row in rows],
            "all_direct_targets_equal_closed_lists": True}


def alpha_one_sources(n: int) -> list[Partition]:
    validate_order(n)
    return [(1,)] + [(b + 1, b) for b in range(1, n)]


def alpha_one_row(source: Partition) -> int:
    if source == (1,):
        return 1
    require(len(source) == 2 and source[0] == source[1] + 1 and source[1] >= 1,
            source)
    return source[1] + 1


def depth_one_certificate(n: int) -> dict:
    validate_order(n)
    records = []
    for source in alpha_one_sources(n):
        sam.validate_high_partition(n, source)
        require(haa.alternating_sum(source) == 1, (n, source))
        row = alpha_one_row(source)
        target = delete_rows(n, (row,))
        tail = tail_deficit_record(n, target)
        require(tail["alpha"] == 1 and tail["tail_deficit"] == (0 if row == 1 else 1),
                (n, source, row, tail))
        records.append({
            "source": list(source), "source_size": sum(source), "deleted_row": row,
            "target": list(target), "tail_deficit": tail["tail_deficit"],
            "second_exponent_conditional_on_C002": n * n - sum(source),
        })
    require(len({tuple(row["target"]) for row in records}) == n, (n, "depth-one collision"))
    require({tuple(row["target"]) for row in records} ==
            set(closed_shallow_targets(n, 1)), (n, "depth-one not exhaustive"))
    return {"n": n, "records": records, "source_count": n, "target_count": n,
            "is_explicit_fiber_bijection": True,
            "is_global_involution": False,
            "exponents_conditional_on_C002_and_symmetry": True}


def depth_two_row_pair(family: str, k: int, parameters: list[int]) -> tuple[int, int]:
    if family == "singleton":
        require(k == 1 and parameters == [], (family, k, parameters))
        return (1, 2)
    if family == "two_part":
        require(k >= 2 and parameters == [k - 1], (family, k, parameters))
        return (1, k + 1)
    if family == "three_part":
        require(k >= 3 and parameters == [k - 1], (family, k, parameters))
        return (2, k)
    require(family == "four_part" and len(parameters) == 2, (family, k, parameters))
    a, b = parameters
    require(a >= b + 2 and b >= 1 and a + b == k - 1, (family, k, parameters))
    return (b + 2, a + 2)


def depth_two_records(n: int) -> list[dict]:
    validate_order(n)
    require(n >= 2, n)
    records = []
    for k in range(1, n):
        for item in ats.alpha_two_records(k):
            source = tuple(item["partition"])
            sam.validate_high_partition(n, source)
            pair = depth_two_row_pair(item["family"], k, item["parameters"])
            target = delete_rows(n, pair)
            tail = tail_deficit_record(n, target)
            require(tail["alpha"] == 2, (n, source, pair, tail))
            require(tail["tail_deficit"] == (1 if pair[0] == 1 else 2),
                    (n, source, pair, tail))
            records.append({
                "family": item["family"], "parameters": item["parameters"], "k": k,
                "source": list(source), "source_size": 2 * k, "row_pair": list(pair),
                "target": list(target), "tail_deficit": tail["tail_deficit"],
                "second_exponent_conditional_on_C002": n * n - 2 * k,
            })
    return records


def depth_two_certificate(n: int, *, include_pairs: bool = False) -> dict:
    validate_order(n)
    require(n >= 2, n)
    detailed = include_pairs or n <= 20
    records = depth_two_records(n) if detailed else None
    all_pairs = [(left, right) for left in range(1, n + 1)
                 for right in range(left + 1, n + 1)]
    if records is not None:
        image = [tuple(row["row_pair"]) for row in records]
    else:
        # Arbitrary-order certificates need only the closed row-pair arithmetic,
        # not quadratic-size shifted diagrams for every individual target.
        image = [depth_two_row_pair(item["family"], k, item["parameters"])
                 for k in range(1, n) for item in ats.alpha_two_records(k)]
    require(len(image) == len(set(image)), (n, "depth-two row-pair collision"))
    require(set(image) <= set(all_pairs), (n, "image outside double corners"))
    residual = sorted(set(all_pairs) - set(image))
    expected_sources = n * n // 4
    expected_residual = (n - 1) * (n - 1) // 4
    require(len(image) == expected_sources, (n, len(image), expected_sources))
    require(len(residual) == expected_residual, (n, len(residual), expected_residual))
    require(len(all_pairs) == n * (n - 1) // 2, (n, "target capacity"))
    if records is not None:
        require({tuple(row["target"]) for row in records} ==
                {delete_rows(n, pair) for pair in image}, (n, "target image"))
    if n >= 3:
        require((2, n) in residual, (n, "universal residual pair"))
    first_row_image = [pair for pair in image if pair[0] == 1]
    require(set(first_row_image) == {(1, right) for right in range(2, n + 1)},
            (n, first_row_image, "first-row image coverage"))
    result = {
        "n": n, "source_count": len(image), "target_capacity": len(all_pairs),
        "image_count": len(image), "residual_count": len(residual),
        "closed_source_count": "floor(n^2/4)",
        "closed_residual_count": "floor((n-1)^2/4)",
        "is_explicit_fiber_injection": True, "is_fiber_bijection": False,
        "all_first_row_pairs_are_in_image": True,
        "universal_residual_pair_for_n_at_least_3": [2, n] if n >= 3 else None,
        "exponents_conditional_on_C002_and_symmetry": True,
        "residual_exponents_not_determined": True,
    }
    if include_pairs:
        result["image_pairs"] = [list(pair) for pair in sorted(image)]
        result["residual_pairs"] = [list(pair) for pair in residual]
    return result


def verify_order(n: int) -> dict:
    shallow = shallow_classification_certificate(n)
    one = depth_one_certificate(n)
    two = depth_two_certificate(n, include_pairs=True) if n >= 2 else None
    high = sam.fitted_high_partitions(n)
    actual_one = [mu for mu in high if haa.alternating_sum(mu) == 1]
    require(set(actual_one) == set(alpha_one_sources(n)), (n, "alpha-one source census"))
    if n >= 2:
        actual_two = [mu for mu in high if haa.alternating_sum(mu) == 2]
        closed_two = [tuple(row["source"]) for row in depth_two_records(n)]
        require(set(actual_two) == set(closed_two) and len(actual_two) == len(closed_two),
                (n, actual_two, closed_two, "alpha-two source census"))
    return {
        "n": n, "shallow_target_counts": shallow["target_counts_alpha_0_1_2"],
        "high_alpha_one_sources": len(actual_one),
        "high_alpha_two_sources": len(closed_two) if n >= 2 else 0,
        "depth_one_bijection_checked": True,
        "depth_two_injection_checked": n >= 2,
        "all_high_shallow_sources_match_closed_families": True,
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    shallow = [shallow_classification_certificate(n) for n in range(1, max_n + 1)]
    one = [depth_one_certificate(n) for n in range(1, 21)]
    two_records = [{"n": n, "records": depth_two_records(n)} for n in range(2, 21)]
    two_orders = [depth_two_certificate(n, include_pairs=n <= 20) for n in range(2, 101)]
    detailed_two_count = sum(len(row["records"]) for row in two_records)
    result = {
        "metadata": {
            "witness_kind": "target-tail-deficit-fibers-round105-v1",
            "round": 105, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "tail_deficit_is_global_target_coordinate": True,
            "depth_one_bijection_is_global_involution": False,
            "depth_two_injection_is_forced_assignment": False,
            "source_exponents_conditional_on_C002": True,
            "C002_proved_or_disproved": False,
            "residual_area_two_exponents_determined": False,
            "global_path_partner_involution_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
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
            "residual_capacity": "binomial(n,2)-floor(n^2/4)=floor((n-1)^2/4)",
        },
        "orders": orders, "shallow_classifications": shallow,
        "depth_one_certificates": one, "depth_two_detailed_orders": two_records,
        "depth_two_order_certificates": two_orders,
        "summary": {
            "orders_enumerated": [1, max_n],
            "shallow_targets_checked": sum(sum(row["shallow_target_counts"])
                                            for row in orders),
            "depth_one_bijections_checked": len(one),
            "depth_one_source_records": sum(row["source_count"] for row in one),
            "depth_two_detailed_source_records": detailed_two_count,
            "depth_two_formula_orders": len(two_orders),
            "depth_two_injections_checked": len(two_orders),
            "universal_residual_pair": [2, "n"],
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }
    return result


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis(raw.get("generation", {}).get("max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--output")
    parser.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else DEFAULT_WITNESS
    if output.exists() and not args.force:
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
