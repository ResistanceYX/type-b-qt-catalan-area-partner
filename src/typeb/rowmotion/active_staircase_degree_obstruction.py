#!/usr/bin/env python3
"""Round 104: variable-size active transport with a staircase-degree coordinate.

For a high strict partition mu, write h=|mu|, alpha=alpha(mu), active pair
(lambda,k), r=|lambda| and N=n^2.  If an arbitrary transported active partition
lambda_circ has size rho and first part A, the C002 target-size requirement
forces k_circ=N-alpha-2rho-A and alpha(nu)=N-alpha-2rho.

The new mechanism chooses lambda_circ=(d,d-1,...,1), allowing d to depend on
the complete source.  Then k_circ=N-alpha-d(d+2), and Sylvester's bijection
gives the closed target (N-alpha-d^2,2d-1,2d-3,...,1), with zero parts omitted.
It fits the shifted staircase exactly when d<=n-1 and
(n-1)^2-d^2 <= alpha <= N-d(d+2).  For n>=4 the high region has exactly three
bands: alpha=0,1 uses only d=n-1; 2<=alpha<=2n-4 has no feasible degree; and
2n-3<=alpha<=2n-1 uses only d=n-2.  Thus mu=(2) is an unconditional
longest-string obstruction.  Under C002, the n high alpha=1 sources collide.
No saved target is read and no natural area partner is constructed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import sylvester_active_mate_obstruction as sam

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "活动弦楼梯次运输.json"


class VerificationError(ValueError):
    """A staircase-degree, active-coordinate, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_partition(partition: Partition, *, strict: bool = False) -> None:
    require(isinstance(partition, tuple), partition)
    require(all(type(part) is int and part > 0 for part in partition), partition)
    if strict:
        require(all(partition[i] > partition[i + 1]
                    for i in range(len(partition) - 1)), partition)
    else:
        require(all(partition[i] >= partition[i + 1]
                    for i in range(len(partition) - 1)), partition)


def validate_high_partition(n: int, partition: Partition) -> None:
    validate_order(n)
    validate_partition(partition, strict=True)
    require(sum(partition) < 2 * n, (n, partition, "not high"))
    require(gsp.elo.shifted_cells(partition) <= gsp.transformed_triangle(n),
            (n, partition, "source does not fit"))


def staircase(d: int) -> Partition:
    require(type(d) is int and d >= 0, d)
    return tuple(range(d, 0, -1))


def closed_target(n: int, alpha: int, d: int) -> Partition:
    """Closed Sylvester target; valid only after the transport checks pass."""
    first = n * n - alpha - d * d
    return tuple(part for part in [first, *range(2 * d - 1, 0, -2)] if part > 0)


def fitting_window(n: int, alpha: int, d: int) -> bool:
    """Necessary and sufficient staircase-containment window."""
    return (0 <= d <= n - 1 and
            (n - 1) ** 2 - d * d <= alpha <= n * n - d * (d + 2))


def staircase_degree_transport(n: int, alpha: int, d: int, *,
                               algorithm_check: bool = False) -> dict:
    """Transport one high exponent using output ordinary staircase degree d."""
    validate_order(n)
    require(type(alpha) is int and 0 <= alpha < 2 * n, (n, alpha))
    require(type(d) is int and 0 <= d < n, (n, d))
    N = n * n
    output_lambda = staircase(d)
    rho = d * (d + 1) // 2
    k_circ = N - alpha - d * (d + 2)
    target_alpha = N - alpha - d * (d + 1)
    formula_fit = fitting_window(n, alpha, d)
    target: Partition | None = None
    target_fits = False
    if k_circ >= 0:
        target = closed_target(n, alpha, d)
        require(sum(target) == N - alpha, (n, alpha, d, target, "target size"))
        require(haa.alternating_sum(target) == target_alpha,
                (n, alpha, d, target, "target alternating sum"))
        require(target == () or target[0] >= 2 * d,
                (n, alpha, d, target, "strict first/tail interface"))
        target_fits = (gsp.elo.shifted_cells(target) <= gsp.transformed_triangle(n))
        require(target_fits == formula_fit,
                (n, alpha, d, target, target_fits, formula_fit, "fitting window"))
        if algorithm_check:
            theta = haa.odd_from_active_pair(output_lambda, k_circ)
            algorithm_target = haa.sylvester_image(theta)
            require(algorithm_target == target,
                    (n, alpha, d, theta, algorithm_target, target, "Sylvester formula"))
            require(haa.active_pair_from_odd(theta) == (output_lambda, k_circ),
                    (n, alpha, d, theta, "active inverse"))
    else:
        require(not formula_fit, (n, alpha, d, "negative k cannot fit"))
    return {
        "degree": d,
        "output_lambda": list(output_lambda),
        "output_lambda_size": rho,
        "required_target_k": k_circ,
        "target_k_is_nonnegative": k_circ >= 0,
        "target_alternating_sum": target_alpha,
        "target_partition": None if target is None else list(target),
        "target_size": None if target is None else sum(target),
        "required_target_size": N - alpha,
        "target_fits_staircase": target_fits,
        "closed_fitting_window": formula_fit,
        "sylvester_algorithm_cross_checked": bool(algorithm_check and k_circ >= 0),
    }


def closed_band_degrees(n: int, alpha: int) -> list[int]:
    """Arbitrary-order high-band classification, with n<=3 listed separately."""
    validate_order(n)
    require(type(alpha) is int and 0 <= alpha < 2 * n, (n, alpha))
    if n == 1:
        return [0]
    if n == 2:
        return {0: [1], 1: [0, 1], 2: [0], 3: [0]}[alpha]
    if n == 3:
        return {0: [2], 1: [2], 2: [], 3: [1], 4: [0, 1], 5: [0, 1]}[alpha]
    if alpha <= 1:
        return [n - 1]
    if alpha <= 2 * n - 4:
        return []
    return [n - 2]


def feasible_degrees(n: int, alpha: int) -> list[int]:
    validate_order(n)
    require(type(alpha) is int and 0 <= alpha < 2 * n, (n, alpha))
    return [d for d in range(n) if fitting_window(n, alpha, d)]


def band_certificate(n: int) -> dict:
    """Check the closed band law against the proved fitting window at order n."""
    validate_order(n)
    degree_lists = []
    for alpha in range(2 * n):
        direct = feasible_degrees(n, alpha)
        closed = closed_band_degrees(n, alpha)
        require(direct == closed, (n, alpha, direct, closed, "band classification"))
        degree_lists.append(closed)
    expected_fits = {1: 2, 2: 7, 3: 10}.get(n, n + 5)
    # The count of feasible (source,degree) pairs uses the exact high-fiber
    # sizes proved in Section 110, not an enumeration for general n.
    actual_fits = sum(_high_fiber_size(n, alpha) * len(degrees)
                      for alpha, degrees in enumerate(degree_lists))
    require(actual_fits == expected_fits, (n, actual_fits, expected_fits))
    return {
        "n": n,
        "degree_lists_by_alpha": degree_lists,
        "feasible_source_degree_pairs": actual_fits,
        "closed_band_law_matches_window": True,
    }


def _high_fiber_size(n: int, alpha: int) -> int:
    """Exact number of fitted strict high partitions with given alternating sum.

    Only the five alpha classes that can fit a staircase-degree target are
    needed for the arbitrary-order fitting count.  Other classes return zero
    here and are explicitly marked as not contributing to that count.
    """
    if alpha == 0:
        return 1
    if alpha == 1:
        return n
    if n >= 3 and alpha == 2 * n - 3:
        return 2
    if alpha in (2 * n - 2, 2 * n - 1):
        return 1
    return 0


def high_assignment_record(n: int, partition: Partition) -> dict:
    validate_high_partition(n, partition)
    h = sum(partition)
    alpha = haa.alternating_sum(partition)
    lam, k = sam.active_pair_from_strict(partition)
    r = sum(lam)
    require(h == 2 * r + alpha and alpha == (lam[0] if lam else 0) + k,
            (n, partition, lam, k, "source active identities"))
    assignments = [staircase_degree_transport(n, alpha, d, algorithm_check=True)
                   for d in range(n)]
    good = [row["degree"] for row in assignments if row["target_fits_staircase"]]
    require(good == closed_band_degrees(n, alpha),
            (n, partition, good, closed_band_degrees(n, alpha)))
    for row in assignments:
        row["size_potential_delta"] = row["output_lambda_size"] - r
        require(row["required_target_k"] ==
                n * n - h - 2 * row["size_potential_delta"] - row["degree"],
                (n, partition, row, "variable-size potential formula"))
    return {
        "n": n,
        "partition": list(partition),
        "size": h,
        "alternating_sum": alpha,
        "active_lambda": list(lam),
        "active_lambda_size": r,
        "active_k": k,
        "assignments": assignments,
        "feasible_degrees": good,
        "source_high_alpha_value_conditional_on_C002": True,
    }


def depth_two_certificate(n: int) -> dict:
    require(type(n) is int and n >= 3, n)
    source: Partition = (2,)
    validate_high_partition(n, source)
    require(haa.alternating_sum(source) == 2, (n, source))
    require(feasible_degrees(n, 2) == [], (n, "depth-two degree window"))
    return {
        "n": n,
        "source_partition": [2],
        "source_second_exponent": 2,
        "source_value_from_unique_longest_string": True,
        "conditional_on_C002": False,
        "feasible_degrees": [],
        "every_source_dependent_staircase_degree_fails": True,
    }


def alpha_one_collision_certificate(n: int) -> dict:
    require(type(n) is int and n >= 3, n)
    sources: list[Partition] = [(1,)] + [(b + 1, b) for b in range(1, n)]
    for source in sources:
        validate_high_partition(n, source)
        require(haa.alternating_sum(source) == 1, (n, source))
        require(closed_band_degrees(n, 1) == [n - 1], (n, source))
    row = staircase_degree_transport(n, 1, n - 1, algorithm_check=n <= 20)
    expected = tuple([2 * n - 2, *range(2 * n - 3, 0, -2)])
    require(tuple(row["target_partition"]) == expected, (n, row, expected))
    require(row["required_target_k"] == 0 and row["target_fits_staircase"],
            (n, row, "alpha-one common target"))
    return {
        "n": n,
        "source_partitions": [list(source) for source in sources],
        "source_count": n,
        "common_alternating_sum": 1,
        "unique_feasible_degree": n - 1,
        "common_target_partition": list(expected),
        "common_target_size": n * n - 1,
        "all_source_values_conditional_on_C002_except_one_part": True,
        "injectivity_obstruction_conditional_on_C002": True,
        "collision_multiplicity": n,
    }


def two_part_certificate(n: int, a: int, b: int) -> dict:
    """Independent prediction on the complete high two-part source family."""
    validate_order(n)
    require(type(a) is int and type(b) is int, (n, a, b))
    require(b >= 1 and a > b and a + b < 2 * n, (n, a, b))
    source: Partition = (a, b)
    validate_high_partition(n, source)
    alpha = a - b
    degrees = feasible_degrees(n, alpha)
    require(degrees == closed_band_degrees(n, alpha), (n, a, b, degrees))
    assignments = [staircase_degree_transport(n, alpha, d, algorithm_check=True)
                   for d in degrees]
    if n >= 4:
        if a == b + 1:
            prediction_class = "consecutive_alpha_one_collision"
            require(degrees == [n - 1], (n, a, b, degrees))
        elif (a, b) == (2 * n - 2, 1):
            prediction_class = "exceptional_high_two_part"
            require(degrees == [n - 2], (n, a, b, degrees))
        else:
            prediction_class = "no_fitting_staircase_degree"
            require(degrees == [], (n, a, b, degrees))
    else:
        prediction_class = "low_order_exception_listed_by_band_certificate"
    return {
        "n": n,
        "a": a,
        "b": b,
        "source_partition": [a, b],
        "source_size": a + b,
        "alternating_sum": alpha,
        "prediction_class": prediction_class,
        "feasible_degrees": degrees,
        "feasible_targets": assignments,
        "source_high_alpha_value_conditional_on_C002": True,
    }


def two_part_order_certificate(n: int) -> dict:
    require(type(n) is int and n >= 4, n)
    consecutive = [(b + 1, b) for b in range(1, n)]
    exceptional = (2 * n - 2, 1)
    for a, b in consecutive:
        require(a + b < 2 * n and a - b == 1, (n, a, b))
    require(sum(exceptional) == 2 * n - 1 and exceptional[0] - exceptional[1] == 2 * n - 3,
            (n, exceptional))
    common = staircase_degree_transport(n, 1, n - 1)
    special = staircase_degree_transport(n, 2 * n - 3, n - 2)
    expected_special = tuple([2 * n - 1, *range(2 * n - 5, 0, -2)])
    require(tuple(special["target_partition"]) == expected_special,
            (n, special, expected_special))
    require(special["required_target_k"] == 3, (n, special))
    return {
        "n": n,
        "consecutive_source_count": n - 1,
        "consecutive_common_target": common["target_partition"],
        "exceptional_source": list(exceptional),
        "exceptional_target": special["target_partition"],
        "exceptional_target_k": 3,
        "all_other_two_part_sources_have_no_fitting_degree": True,
        "feasible_two_part_source_degree_pairs": n,
        "prediction_classes": 2,
    }


def verify_order(n: int) -> dict:
    validate_order(n)
    partitions = sam.fitted_high_partitions(n)
    records = [high_assignment_record(n, mu) for mu in partitions]
    assignment_count = sum(len(row["assignments"]) for row in records)
    fits = sum(len(row["feasible_degrees"]) for row in records)
    expected_fits = {1: 2, 2: 7, 3: 10}.get(n, n + 5)
    require(fits == expected_fits, (n, fits, expected_fits))
    return {
        "n": n,
        "high_partitions_checked": len(records),
        "source_degree_assignments_checked": assignment_count,
        "negative_target_k_records": sum(not assignment["target_k_is_nonnegative"]
                                         for row in records
                                         for assignment in row["assignments"]),
        "feasible_source_degree_pairs": fits,
        "all_sylvester_targets_cross_checked_for_nonnegative_k": True,
        "all_feasible_degrees_match_closed_bands": True,
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    high_records = [high_assignment_record(n, mu)
                    for n in range(1, max_n + 1) for mu in sam.fitted_high_partitions(n)]
    bands = [band_certificate(n) for n in range(1, 101)]
    depth_two = [depth_two_certificate(n) for n in range(3, 101)]
    collisions = [alpha_one_collision_certificate(n) for n in range(3, 101)]
    two_part_orders = [two_part_order_certificate(n) for n in range(4, 101)]
    two_part = [two_part_certificate(n, a, b)
                for n in range(2, 21) for b in range(1, n)
                for a in range(b + 1, 2 * n - b)]
    two_part_fits = sum(len(row["feasible_targets"]) for row in two_part)
    require(two_part_fits == 209, ("two-part fitting predictions", two_part_fits))
    result = {
        "metadata": {
            "witness_kind": "active-staircase-degree-transport-round104-v1",
            "round": 104,
            "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "classical_Sylvester_bijection_claimed_as_new": False,
            "staircase_degree_may_depend_on_complete_source": True,
            "variable_size_active_reallocation_included": True,
            "unconditional_depth_two_obstruction": True,
            "alpha_one_collision_conditional_on_C002": True,
            "C002_proved_or_disproved": False,
            "non_staircase_output_shapes_excluded": False,
            "other_coordinates_or_global_mechanisms_excluded": False,
            "global_path_partner_involution_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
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
        "orders": orders,
        "high_records": high_records,
        "band_certificates": bands,
        "unconditional_depth_two_certificates": depth_two,
        "conditional_alpha_one_collision_certificates": collisions,
        "two_part_order_certificates": two_part_orders,
        "two_part_prediction_records": two_part,
        "summary": {
            "orders_enumerated": [1, max_n],
            "high_partitions_checked": sum(row["high_partitions_checked"] for row in orders),
            "source_degree_assignments_checked": sum(row["source_degree_assignments_checked"]
                                                      for row in orders),
            "negative_target_k_records": sum(row["negative_target_k_records"] for row in orders),
            "feasible_source_degree_pairs": sum(row["feasible_source_degree_pairs"]
                                                 for row in orders),
            "low_order_feasible_counts": [row["feasible_source_degree_pairs"]
                                            for row in orders[:3]],
            "band_formula_orders": len(bands),
            "unconditional_depth_two_obstructions": len(depth_two),
            "conditional_alpha_one_collision_orders": len(collisions),
            "new_two_part_prediction_records": len(two_part),
            "new_two_part_feasible_source_degree_pairs": two_part_fits,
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
