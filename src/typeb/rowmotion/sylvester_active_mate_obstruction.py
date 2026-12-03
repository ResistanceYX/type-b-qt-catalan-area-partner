#!/usr/bin/env python3
"""Round 101: Sylvester active-lambda-preserving symmetric-mate obstruction.

A strict partition mu has Sylvester active coordinates (lambda,k), with
|mu|=2|lambda|+lambda_1+k and alpha(mu)=lambda_1+k.  If a symmetric mate has
the same lambda and the source high term has second exponent alpha, then only
k can change.  The required target is explicit and its first part is
mu_1+n^2-|mu|-alpha(mu).  Staircase containment gives the exact bound
(n-1)^2<=|mu|+alpha(mu)-mu_1.  Since alpha<=mu_1, every high term violates the
reverse inequality for n>=4.  The empty and size-one high terms also give
unconditional longest-string obstructions.  No target file is read.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa
from typeb.core import research

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "sylvester-active-mate-obstruction.json"


class VerificationError(ValueError):
    """An active-coordinate, mate, staircase, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_strict_partition(partition: Partition) -> None:
    """Validate public inputs with this module's public exception type."""
    require(isinstance(partition, tuple), partition)
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), partition)


def validate_high_partition(n: int, partition: Partition) -> None:
    validate_order(n)
    validate_strict_partition(partition)
    require(sum(partition) < 2 * n, (n, partition, "not a high partition"))
    require(gsp.elo.shifted_cells(partition) <= gsp.transformed_triangle(n),
            (n, partition, "partition does not fit the shifted staircase"))


def active_pair_from_strict(partition: Partition) -> tuple[Partition, int]:
    """Invert Sylvester through the active-pair parametrization, uniquely."""
    validate_strict_partition(partition)
    size = sum(partition)
    alpha = haa.alternating_sum(partition)
    require((size - alpha) % 2 == 0, partition)
    lambda_size = (size - alpha) // 2
    hits: list[tuple[Partition, int]] = []
    for lam in research.partitions(lambda_size):
        largest = lam[0] if lam else 0
        k = alpha - largest
        if k < 0:
            continue
        theta = haa.odd_from_active_pair(lam, k)
        if haa.sylvester_image(theta) == partition:
            hits.append((lam, k))
    require(len(hits) == 1, (partition, hits, "Sylvester active-pair uniqueness"))
    lam, k = hits[0]
    require(sum(lam) == lambda_size, (partition, lam))
    require(k == alpha - (lam[0] if lam else 0), (partition, lam, k))
    return lam, k


def fitted_high_partitions(n: int) -> list[Partition]:
    validate_order(n)
    return [mu for mu in gsp.fitted_strict_partitions(n) if sum(mu) < 2 * n]


def active_preserving_mate(n: int, partition: Partition) -> dict:
    """Return the unique same-lambda mate forced by a high alpha term.

    The high-term value alpha is conditional on C002 except for the explicitly
    separated longest-string inputs.  The algebra and staircase obstruction do
    not themselves assume or prove C002.
    """
    validate_high_partition(n, partition)
    size = sum(partition)
    alpha = haa.alternating_sum(partition)
    first = partition[0] if partition else 0
    require(alpha <= first, (partition, alpha, first, "alpha exceeds first part"))
    lam, k = active_pair_from_strict(partition)
    lambda_size = sum(lam)
    require(size == 2 * lambda_size + alpha, (partition, lam, alpha))
    delta = n * n - size - alpha
    target_k = k + delta
    target_first = first + delta
    size_bound = size + alpha - first
    bound_triggered = (n - 1) ** 2 > size_bound
    if bound_triggered:
        require(target_first > 2 * n - 1,
                (n, partition, target_first, size_bound, "bound algebra"))

    target: Partition | None = None
    if target_k >= 0:
        theta = haa.odd_from_active_pair(lam, target_k)
        target = haa.sylvester_image(theta)
        require((target[0] if target else 0) == target_first,
                (n, partition, target, target_first, "one-part transport"))
        require(target[1:] == partition[1:],
                (n, partition, target, "tail changed under one-part transport"))
        require(sum(target) == n * n - alpha,
                (n, partition, target, "target size"))
        require(haa.alternating_sum(target) == n * n - alpha - 2 * lambda_size,
                (n, partition, target, "target alternating sum"))
    target_fits = bool(target is not None and
                       gsp.elo.shifted_cells(target) <= gsp.transformed_triangle(n))
    if bound_triggered:
        require(not target_fits, (n, partition, target, "bound did not exclude mate"))
    if n >= 4:
        require(bound_triggered and not target_fits,
                (n, partition, target, "universal high obstruction"))
    return {
        "n": n,
        "partition": list(partition),
        "size": size,
        "alternating_sum": alpha,
        "first_part": first,
        "active_lambda": list(lam),
        "active_lambda_size": lambda_size,
        "active_k": k,
        "first_part_shift": delta,
        "required_target_k": target_k,
        "required_target_first_part": target_first,
        "size_bound_A": size_bound,
        "bound_triggered": bound_triggered,
        "target_partition": list(target) if target is not None else None,
        "target_size": sum(target) if target is not None else None,
        "target_alternating_sum": haa.alternating_sum(target) if target is not None else None,
        "target_fits_staircase": target_fits,
        "required_target_size": n * n - alpha,
        "high_alpha_value_conditional_on_C002": True,
        "active_lambda_preserved": True,
    }


def forced_longest_string_certificate(n: int, depth: int) -> dict:
    """Unconditional obstruction from depth zero or one of the longest string."""
    require(type(depth) is int and depth in (0, 1), depth)
    validate_order(n)
    partition: Partition = () if depth == 0 else (1,)
    record = active_preserving_mate(n, partition)
    expected_first = n * n if depth == 0 else n * n - 1
    require(record["required_target_first_part"] == expected_first,
            (n, depth, record))
    is_obstruction = n >= depth + 2
    require(is_obstruction == (not record["target_fits_staircase"]),
            (n, depth, record))
    return {
        "n": n,
        "depth": depth,
        "source_partition": list(partition),
        "source_second_exponent_forced_by_longest_string": depth,
        "source_value_is_conditional_on_C002": False,
        "required_same_lambda_target": record["target_partition"],
        "required_target_first_part": expected_first,
        "maximum_allowed_first_part": 2 * n - 1,
        "target_fits_staircase": record["target_fits_staircase"],
        "is_unconditional_obstruction": is_obstruction,
    }


def universal_high_certificate(n: int) -> dict:
    """Prove the all-high-terms obstruction for n>=4 without enumeration."""
    validate_order(n)
    require(n >= 4, n)
    require((n - 1) ** 2 > 2 * n - 1, n)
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


def verify_order(n: int) -> dict:
    records = [active_preserving_mate(n, mu) for mu in fitted_high_partitions(n)]
    expected = sum(gsp.elo.distinct_partition_counts(2 * n - 1))
    require(len(records) == expected, (n, len(records), expected))
    if n >= 4:
        require(all(row["bound_triggered"] for row in records), n)
        require(not any(row["target_fits_staircase"] for row in records), n)
    return {
        "n": n,
        "high_partitions_checked": len(records),
        "same_lambda_targets_fitting_staircase": sum(row["target_fits_staircase"] for row in records),
        "bound_triggered_records": sum(row["bound_triggered"] for row in records),
        "negative_target_k_records": sum(row["required_target_k"] < 0 for row in records),
        "all_high_terms_obstructed": n >= 4,
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    records = [active_preserving_mate(n, mu)
               for n in range(1, max_n + 1) for mu in fitted_high_partitions(n)]
    empty_forced = [forced_longest_string_certificate(n, 0) for n in range(2, 101)]
    depth_one_forced = [forced_longest_string_certificate(n, 1) for n in range(3, 101)]
    universal = [universal_high_certificate(n) for n in range(4, 101)]
    require(all(row["is_unconditional_obstruction"] for row in empty_forced), "empty forced")
    require(all(row["is_unconditional_obstruction"] for row in depth_one_forced), "depth one forced")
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
        "unconditional_empty_endpoint_records": empty_forced,
        "unconditional_depth_one_records": depth_one_forced,
        "universal_high_certificates": universal,
        "summary": {
            "orders_enumerated": [1, max_n],
            "high_partitions_checked": sum(row["high_partitions_checked"] for row in orders),
            "same_lambda_targets_fitting_staircase": sum(row["same_lambda_targets_fitting_staircase"] for row in orders),
            "unconditional_empty_obstructions": len(empty_forced),
            "unconditional_depth_one_obstructions": len(depth_one_forced),
            "universal_high_formula_orders": len(universal),
            "all_high_terms_obstructed_from_order": 4,
            "finite_low_order_fitting_exceptions_retained": True,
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
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
