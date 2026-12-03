#!/usr/bin/env python3
"""Round 102: active-lambda staircase-deficit transport obstructions.

For a high strict partition mu, its Sylvester active ordinary partition lambda
has size r<n and therefore fits the ordinary staircase (n-1,...,1).  The two
longest-string endpoints suggest transporting lambda by rotated row deficits.
This map is explicit but is not an involution: (2) and (1,1) have the same
deficit rearrangement for every n>=3.

If the source high second exponent is alpha(mu), the transported active k is
forced to be k_circ=n+2r-alpha(mu)-lambda_circ_1.  For mu=(a), this is 1-a.
Thus a=2 gives an unconditional longest-string obstruction for every n>=2;
all a>=3 give the same obstruction conditionally on C002.  The new family
mu=(a,1) instead has k_circ=5-a.  No target file is read and no natural area
partner is constructed.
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
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "活动弦楼梯亏量.json"


class VerificationError(ValueError):
    """An active-coordinate, staircase-deficit, or witness check failed."""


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
    require(sum(partition) < 2 * n, (n, partition, "not a high partition"))
    require(gsp.elo.shifted_cells(partition) <= gsp.transformed_triangle(n),
            (n, partition, "partition does not fit the shifted staircase"))


def ordinary_staircase(n: int) -> Partition:
    """Return (n-1,n-2,...,1), including the empty n=1 case."""
    validate_order(n)
    return tuple(range(n - 1, 0, -1))


def fits_ordinary_staircase(n: int, partition: Partition) -> bool:
    validate_order(n)
    validate_partition(partition)
    return (len(partition) <= n - 1 and
            all(part <= n - 1 - row for row, part in enumerate(partition)))


def rotated_deficit_rearrangement(n: int, partition: Partition) -> Partition:
    """Sort the rotated staircase row deficits i-lambda_{n-i}, i=1..n-1.

    This is a size-complementing rearrangement, not an involution.  The public
    name deliberately avoids calling it a general staircase complement.
    """
    validate_order(n)
    validate_partition(partition)
    require(fits_ordinary_staircase(n, partition), (n, partition, "outside staircase"))
    m = n - 1
    padded = partition + (0,) * (m - len(partition))
    deficits = sorted((i - padded[m - i] for i in range(1, m + 1)), reverse=True)
    while deficits and deficits[-1] == 0:
        deficits.pop()
    result = tuple(deficits)
    require(sum(result) + sum(partition) == n * (n - 1) // 2,
            (n, partition, result, "deficit size"))
    require(fits_ordinary_staircase(n, result), (n, partition, result))
    return result


def high_lambda_certificate(n: int) -> dict:
    """Prove the high-active-lambda fitting bound without enumeration."""
    validate_order(n)
    return {
        "n": n,
        "ordinary_staircase": list(ordinary_staircase(n)),
        "lambda_size_strictly_less_than_n": True,
        "length_at_most_lambda_size": True,
        "row_bound": "lambda_i<=r-i+1<=n-i for i<=length(lambda)",
        "every_high_active_lambda_fits": True,
    }


def active_deficit_mate(n: int, partition: Partition) -> dict:
    """Return the active mate forced by rotated lambda-deficit transport.

    The source value alpha is conditional on C002 except in separately labelled
    longest-string certificates.  A nonnegative k does not imply staircase fit.
    """
    validate_high_partition(n, partition)
    size = sum(partition)
    alpha = haa.alternating_sum(partition)
    lam, k = sam.active_pair_from_strict(partition)
    r = sum(lam)
    require(r < n, (n, partition, lam, r, "high lambda size bound"))
    require(fits_ordinary_staircase(n, lam), (n, partition, lam))
    transported = rotated_deficit_rearrangement(n, lam)
    transported_first = transported[0] if transported else 0
    target_k = n + 2 * r - alpha - transported_first
    target: Partition | None = None
    target_fits = False
    if target_k >= 0:
        theta = haa.odd_from_active_pair(transported, target_k)
        target = haa.sylvester_image(theta)
        require(sum(target) == n * n - alpha,
                (n, partition, target, "transported target size"))
        require(haa.alternating_sum(target) == n + 2 * r - alpha,
                (n, partition, target, "transported target alpha"))
        target_fits = gsp.elo.shifted_cells(target) <= gsp.transformed_triangle(n)
    return {
        "n": n,
        "partition": list(partition),
        "size": size,
        "alternating_sum": alpha,
        "active_lambda": list(lam),
        "active_lambda_size": r,
        "active_k": k,
        "high_active_lambda_fits_staircase": True,
        "transported_lambda": list(transported),
        "transported_lambda_size": sum(transported),
        "transported_lambda_first_part": transported_first,
        "required_target_k": target_k,
        "target_partition": list(target) if target is not None else None,
        "target_size": sum(target) if target is not None else None,
        "target_alternating_sum": haa.alternating_sum(target) if target is not None else None,
        "target_fits_staircase": target_fits,
        "required_target_size": n * n - alpha,
        "source_high_alpha_value_conditional_on_C002": True,
        "transport_is_injective_on_active_lambdas": False,
    }


def one_part_certificate(n: int, a: int) -> dict:
    """The exact one-part family mu=(a), including empty a=0."""
    validate_order(n)
    require(type(a) is int and 0 <= a < 2 * n, (n, a))
    partition: Partition = () if a == 0 else (a,)
    row = active_deficit_mate(n, partition)
    require(row["active_lambda"] == [] and row["active_k"] == a,
            (n, a, row, "one-part active coordinates"))
    require(row["transported_lambda"] == list(ordinary_staircase(n)), (n, a, row))
    require(row["required_target_k"] == 1 - a, (n, a, row))
    expected_target: Partition | None = None
    if a == 0:
        expected_target = gsp.staircase(n)
    elif a == 1:
        expected_target = () if n == 1 else (2 * n - 2,) + gsp.staircase(n)[1:]
    if expected_target is not None:
        require(row["target_partition"] == list(expected_target), (n, a, row))
        require(row["target_fits_staircase"], (n, a, row))
    source_conditional = a >= 3
    return {
        "n": n,
        "a": a,
        "source_partition": list(partition),
        "source_second_exponent": a,
        "source_value_is_conditional_on_C002": source_conditional,
        "transported_lambda": row["transported_lambda"],
        "required_target_k": row["required_target_k"],
        "required_target_size": n * n - a,
        "target_partition": row["target_partition"],
        "target_fits_staircase": row["target_fits_staircase"],
        "is_obstruction": a >= 2,
        "is_unconditional_longest_string_obstruction": a == 2 and n >= 2,
        "endpoint_target_is_full_or_first_part_reduced_staircase": a <= 1,
    }


def two_part_certificate(n: int, a: int) -> dict:
    """New prediction family mu=(a,1), with required k_circ=5-a."""
    validate_order(n)
    require(type(a) is int and a >= 2 and a + 1 < 2 * n, (n, a))
    partition = (a, 1)
    row = active_deficit_mate(n, partition)
    require(row["active_lambda"] == [1] and row["active_k"] == a - 2,
            (n, a, row, "two-part active coordinates"))
    require(row["transported_lambda_first_part"] == max(n - 2, 0), (n, a, row))
    require(row["required_target_k"] == 5 - a, (n, a, row))
    return {
        "n": n,
        "a": a,
        "source_partition": list(partition),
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


def deficit_collision_certificate(n: int) -> dict:
    """The same two lambda inputs collide for every n>=3."""
    validate_order(n)
    require(n >= 3, n)
    first: Partition = (2,)
    second: Partition = (1, 1)
    first_image = rotated_deficit_rearrangement(n, first)
    second_image = rotated_deficit_rearrangement(n, second)
    require(first_image == second_image, (n, first_image, second_image))
    require(sum(first_image) == n * (n - 1) // 2 - 2, (n, first_image))
    return {
        "n": n,
        "first_lambda": list(first),
        "second_lambda": list(second),
        "common_transported_lambda": list(first_image),
        "common_size": sum(first_image),
        "inputs_distinct": True,
        "transport_is_injective": False,
        "transport_is_involution": False,
    }


def one_part_conditional_order_certificate(n: int) -> dict:
    """Check all one-part a>=3 high terms at one order, conditional on C002."""
    validate_order(n)
    require(n >= 2, n)
    rows = [one_part_certificate(n, a) for a in range(3, 2 * n)]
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


def verify_order(n: int) -> dict:
    records = [active_deficit_mate(n, mu) for mu in sam.fitted_high_partitions(n)]
    expected = sum(gsp.elo.distinct_partition_counts(2 * n - 1))
    require(len(records) == expected, (n, len(records), expected))
    return {
        "n": n,
        "high_partitions_checked": len(records),
        "negative_target_k_records": sum(row["required_target_k"] < 0 for row in records),
        "nonnegative_target_k_records": sum(row["required_target_k"] >= 0 for row in records),
        "targets_fitting_staircase": sum(row["target_fits_staircase"] for row in records),
        "nonnegative_k_but_unfit_targets": sum(row["required_target_k"] >= 0 and
                                                not row["target_fits_staircase"] for row in records),
        "all_high_active_lambdas_fit_ordinary_staircase": True,
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    records = [active_deficit_mate(n, mu)
               for n in range(1, max_n + 1) for mu in sam.fitted_high_partitions(n)]
    high_lambda = [high_lambda_certificate(n) for n in range(1, 101)]
    collisions = [deficit_collision_certificate(n) for n in range(3, 101)]
    endpoints = [one_part_certificate(n, a) for n in range(1, 101) for a in (0, 1)]
    depth_two = [one_part_certificate(n, 2) for n in range(2, 101)]
    conditional = [one_part_conditional_order_certificate(n) for n in range(2, 101)]
    predictions = [two_part_certificate(n, a) for a in (6, 7, 8)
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
        "high_lambda_fit_certificates": high_lambda,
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
            "high_lambda_formula_orders": len(high_lambda),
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
