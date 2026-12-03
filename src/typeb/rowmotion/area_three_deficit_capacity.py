#!/usr/bin/env python3
"""Round 106: area-three tail-deficit recursion and the order-eight capacity cliff.

For n>=2, area-three targets have tail deficits j=1,2,3 with multiplicities
1, binomial(n-1,2), and c_{n-1,3}.  Hence c_{n,3}=n-1+binomial(n,3).
A high alpha=3 source is parametrized by an ordinary lambda with parts at most
three and |lambda|<=n-2.  Sources with at most one part 3 number
Q_n=1+binomial(n-1,2), exactly the capacity of the nonrecursive j=1,2 targets.
Sources with at least two parts 3 are (3,3,rho), |rho|<=n-8, and number
D_n=F_3(n-8).  Thus every injection of the whole source fiber into area-three
targets must send at least D_n sources to the recursive j=3 class; D_n>0 exactly
when n>=8.  This does not force a particular source in an arbitrary injection.

The unique order-eight excess representative is lambda=(3,3), whose strict
source is (5,4,3,2,1).  Under C002 and q,t symmetry, residual terms have count
c_{n,3}-Q_n-D_n and second exponents at most n^2-2n-1.  Neither residual
individual exponents nor a complete injection is determined.  No saved target
is read, no solver is used, and no natural area partner is claimed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path

from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import sylvester_active_mate_obstruction as sam
from typeb.rowmotion import target_tail_deficit_fibers as tdf

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积三亏量容量断崖.json"


class VerificationError(ValueError):
    """An area-three loss, active-source, capacity, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def staircase(n: int) -> Partition:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def bounded_partitions(size: int, max_part: int) -> list[Partition]:
    """Directly enumerate ordinary partitions with every part at most max_part."""
    require(type(size) is int and size >= 0, size)
    require(type(max_part) is int and max_part >= 0, max_part)
    if size == 0:
        return [()]
    if max_part == 0:
        return []
    output: list[Partition] = []

    def visit(remaining: int, upper: int, prefix: list[int]) -> None:
        if remaining == 0:
            output.append(tuple(prefix))
            return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part, prefix + [part])

    visit(size, max_part, [])
    require(len(output) == len(set(output)), (size, max_part, "duplicates"))
    return output


def p3(size: int) -> int:
    """Partitions of size into parts at most three, with two closed evaluations."""
    require(type(size) is int and size >= 0, size)
    by_multiplicities = sum((size - 3 * threes) // 2 + 1
                            for threes in range(size // 3 + 1))
    nearest_square = ((size + 3) ** 2 + 6) // 12
    require(by_multiplicities == nearest_square,
            (size, by_multiplicities, nearest_square, "p3 closed forms"))
    return by_multiplicities


def F2(bound: int) -> int:
    """Cumulative partitions into parts at most two; negative bounds are empty."""
    require(type(bound) is int, bound)
    if bound < 0:
        return 0
    closed = (bound + 2) ** 2 // 4
    direct = sum(size // 2 + 1 for size in range(bound + 1))
    require(closed == direct, (bound, closed, direct, "F2 closed form"))
    return closed


def F3(bound: int) -> int:
    """Cumulative partitions into parts at most three; negative bounds are empty."""
    require(type(bound) is int, bound)
    return sum(p3(size) for size in range(bound + 1)) if bound >= 0 else 0


def target_count(n: int) -> int:
    validate_order(n)
    return 0 if n == 1 else n - 1 + math.comb(n, 3)


def nonrecursive_capacity(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return 1 + math.comb(n - 1, 2)


def excess_source_count(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return F3(n - 8)


def source_count(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return nonrecursive_capacity(n) + excess_source_count(n)


def residual_count(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return target_count(n) - source_count(n)


def area_three_target_records(n: int) -> list[dict]:
    """Enumerate all row losses directly; no closed target list is used as input."""
    validate_order(n)
    if n == 1:
        return []
    full = staircase(n)
    records: list[dict] = []

    def visit(row: int, remaining: int, parts: list[int], losses: list[int]) -> None:
        if row == n:
            if remaining:
                return
            partition = tuple(part for part in parts if part)
            if any(partition[i] <= partition[i + 1]
                   for i in range(len(partition) - 1)):
                return
            tail = tdf.tail_deficit_record(n, partition)
            require(tail["alpha"] == 3, (n, partition, losses, tail))
            deficit = sum(losses[1:])
            require(deficit == tail["tail_deficit"],
                    (n, partition, losses, deficit, tail))
            records.append({
                "partition": list(partition), "row_losses": losses,
                "first_row_loss": losses[0], "tail_deficit": deficit,
                "loss_class": "recursive" if deficit == 3 else "nonrecursive",
            })
            return
        original = full[row]
        for loss in range(min(3, remaining, original) + 1):
            part = original - loss
            if parts and parts[-1] <= part:
                continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])

    visit(0, 3, [], [])
    records.sort(key=lambda row: tuple(row["partition"]), reverse=True)
    require(len(records) == len({tuple(row["partition"]) for row in records}),
            (n, "duplicate area-three targets"))
    return records


def target_certificate(n: int, *, direct: bool = False,
                       include_records: bool = False) -> dict:
    validate_order(n)
    require(n >= 2, n)
    Q = nonrecursive_capacity(n)
    previous = target_count(n - 1)
    histogram = {1: 1, 2: math.comb(n - 1, 2), 3: previous}
    histogram = {key: value for key, value in histogram.items() if value}
    count = target_count(n)
    require(count == Q + previous, (n, count, Q, previous, "target recursion"))
    records = area_three_target_records(n) if direct or include_records else None
    if records is not None:
        actual: dict[int, int] = {}
        for row in records:
            j = row["tail_deficit"]
            actual[j] = actual.get(j, 0) + 1
            losses = row["row_losses"]
            if j == 1:
                require(losses == [2, 1] + [0] * (n - 2),
                        (n, row, "j=1 loss pattern"))
            elif j == 2:
                require(losses[0] == 1 and sorted(losses[1:], reverse=True) ==
                        [1, 1] + [0] * (n - 3), (n, row, "j=2 loss pattern"))
            else:
                require(j == 3 and losses[0] == 0 and sum(losses) == 3,
                        (n, row, "j=3 loss pattern"))
        require(len(records) == count and actual == histogram,
                (n, len(records), count, actual, histogram, "direct target census"))
    result = {
        "n": n, "target_count": count,
        "closed_target_count": "n-1+binomial(n,3)",
        "nonrecursive_target_count": Q,
        "recursive_target_count": previous,
        "tail_deficit_histogram": {str(key): value for key, value in histogram.items()},
        "target_recursion": "c_n=Q_n+c_(n-1), Q_n=1+binomial(n-1,2)",
        "direct_enumeration_checked": records is not None,
    }
    if include_records:
        result["records"] = records
    return result


def alpha_three_source_records(n: int) -> list[dict]:
    """Generate high alpha=3 sources from bounded active ordinary partitions."""
    validate_order(n)
    require(n >= 2, n)
    records: list[dict] = []
    for size in range(n - 1):
        for lam in bounded_partitions(size, 3):
            largest = lam[0] if lam else 0
            k = 3 - largest
            theta = haa.odd_from_active_pair(lam, k)
            source = haa.sylvester_image(theta)
            sam.validate_high_partition(n, source)
            require(haa.alternating_sum(source) == 3 and sum(source) == 3 + 2 * size,
                    (n, lam, source, "source size or alternating sum"))
            require(sam.active_pair_from_strict(source) == (lam, k),
                    (n, lam, k, source, "active inverse"))
            multiplicity = lam.count(3)
            category = ("no_three" if multiplicity == 0 else
                        "exactly_one_three" if multiplicity == 1 else
                        "at_least_two_threes")
            records.append({
                "active_lambda": list(lam), "active_lambda_size": size,
                "active_k": k, "part_three_multiplicity": multiplicity,
                "source_category": category, "source": list(source),
                "source_size": 3 + 2 * size,
                "second_exponent_conditional_on_C002": n * n - 3 - 2 * size,
            })
    require(len(records) == len({tuple(row["source"]) for row in records}),
            (n, "source collision"))
    return records


def capacity_certificate(n: int, *, direct: bool = False,
                         include_records: bool = False) -> dict:
    """Exact source/target capacities; detailed mode also replays every source."""
    validate_order(n)
    require(n >= 2, n)
    Q = nonrecursive_capacity(n)
    D = excess_source_count(n)
    no_three = F2(n - 2)
    one_three = F2(n - 5)
    require(no_three + one_three == Q,
            (n, no_three, one_three, Q, "nonrecursive source capacity"))
    S = source_count(n)
    R = residual_count(n)
    previous = target_count(n - 1)
    require(S == Q + D and R == previous - D,
            (n, S, Q, D, R, previous, "capacity identities"))
    require(R == math.comb(n - 1, 3) + n - 2 - F3(n - 8),
            (n, R, "residual closed form"))
    require((D > 0) == (n >= 8), (n, D, "capacity cliff threshold"))
    records = alpha_three_source_records(n) if direct or include_records else None
    if records is not None:
        categories = {name: sum(row["source_category"] == name for row in records)
                      for name in ["no_three", "exactly_one_three", "at_least_two_threes"]}
        require(len(records) == S, (n, len(records), S, "source census"))
        require(categories == {"no_three": no_three, "exactly_one_three": one_three,
                               "at_least_two_threes": D},
                (n, categories, no_three, one_three, D, "source categories"))
        for row in records:
            lam = tuple(row["active_lambda"])
            if row["source_category"] == "at_least_two_threes":
                require(lam[:2] == (3, 3) and sum(lam[2:]) <= n - 8,
                        (n, row, "excess parametrization"))
    result = {
        "n": n, "target_count": target_count(n), "source_count": S,
        "nonrecursive_target_capacity": Q,
        "no_three_source_count": no_three,
        "exactly_one_three_source_count": one_three,
        "at_least_two_three_source_count": D,
        "nonrecursive_source_capacity_identity":
            "F2(n-2)+F2(n-5)=1+binomial(n-1,2)",
        "minimum_sources_sent_to_recursive_j3_by_any_full_fiber_injection": D,
        "recursive_target_capacity": previous,
        "residual_target_count": R,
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
        "direct_source_enumeration_checked": records is not None,
    }
    if include_records:
        result["records"] = records
    return result


def recursive_tail_certificate(n: int) -> dict:
    """Check that j=3 targets are precisely full first row plus a lower-order target."""
    validate_order(n)
    require(n >= 2, n)
    records = area_three_target_records(n)
    recursive = [row for row in records if row["tail_deficit"] == 3]
    tails = [tuple(row["partition"][1:]) for row in recursive]
    expected = [tuple(row["partition"]) for row in area_three_target_records(n - 1)]
    require(len(tails) == len(set(tails)) and set(tails) == set(expected),
            (n, tails, expected, "recursive tail bijection"))
    for row in recursive:
        require(row["partition"][0] == 2 * n - 1 and row["row_losses"][0] == 0,
                (n, row, "recursive first row"))
    return {"n": n, "recursive_targets": len(recursive),
            "lower_order_targets": len(expected),
            "tail_deletion_is_bijection": True}


def verify_order(n: int) -> dict:
    validate_order(n)
    high = sam.fitted_high_partitions(n)
    actual = [mu for mu in high if haa.alternating_sum(mu) == 3]
    if n == 1:
        require(not actual and not area_three_target_records(n), (n, actual))
        return {"n": n, "area_three_targets": 0, "high_alpha_three_sources": 0,
                "target_classification_checked": True, "source_census_checked": True,
                "recursive_tail_bijection_checked": False}
    target = target_certificate(n, direct=True)
    source = capacity_certificate(n, direct=True)
    generated = [tuple(row["source"]) for row in alpha_three_source_records(n)]
    require(set(generated) == set(actual) and len(generated) == len(actual),
            (n, generated, actual, "high alpha-three census"))
    recursion = recursive_tail_certificate(n)
    return {"n": n, "area_three_targets": target["target_count"],
            "high_alpha_three_sources": source["source_count"],
            "target_classification_checked": True, "source_census_checked": True,
            "recursive_tail_bijection_checked": recursion["tail_deletion_is_bijection"]}


def order_eight_excess_certificate() -> dict:
    n = 8
    require(excess_source_count(n) == 1 and residual_count(n) == 40, n)
    lam: Partition = (3, 3)
    k = 0
    theta = haa.odd_from_active_pair(lam, k)
    source = haa.sylvester_image(theta)
    require(theta == (5, 5, 5) and source == (5, 4, 3, 2, 1),
            (theta, source, "order-eight representative"))
    sam.validate_high_partition(n, source)
    require(haa.alternating_sum(source) == 3 and sum(source) == 15, source)
    require(sam.active_pair_from_strict(source) == (lam, k), source)
    excess = [row for row in alpha_three_source_records(n)
              if row["source_category"] == "at_least_two_threes"]
    require(len(excess) == 1 and tuple(excess[0]["active_lambda"]) == lam,
            (excess, "unique excess representative"))
    return {
        "n": n, "active_lambda": [3, 3], "active_k": k,
        "odd_partition": list(theta), "strict_source": list(source),
        "source_size": 15, "second_exponent_conditional_on_C002": 49,
        "unique_at_least_two_threes_representative": True,
        "unique_excess_under_at_most_one_three_priority_filter": True,
        "forced_to_recursive_class_in_every_arbitrary_injection": False,
        "every_full_fiber_injection_requires_at_least_one_recursive_target": True,
        "nonrecursive_capacity": 22, "source_count": 23, "target_count": 63,
        "residual_target_count": 40,
    }


def build_analysis(max_n: int = 7) -> dict:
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
    result = {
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
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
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
            "order_eight_representative": "lambda=(3,3) -> strict source (5,4,3,2,1)",
        },
        "orders": orders,
        "target_detailed_orders": target_details,
        "source_detailed_orders": source_details,
        "target_formula_orders": target_formulas,
        "capacity_formula_orders": formula_orders,
        "recursive_tail_certificates": recursions,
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
