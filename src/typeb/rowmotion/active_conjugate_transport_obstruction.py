#!/usr/bin/env python3
"""Round 103: Sylvester active-partition conjugate transport obstruction.

Conjugation is an involution on every ordinary partition and preserves its size,
so it avoids the staircase-deficit collisions from round 102.  For a high strict
partition mu with active pair (lambda,k), write h=|mu|, alpha=alpha(mu), r=|lambda|
and ell=lambda'_1.  Requiring the conjugate-active target to have size n^2-alpha
forces k_circ=n^2-h-ell and alpha(nu)=n^2-h.

More generally, every size-preserving active reallocation has k_circ=n^2-h-L
and alpha(nu)=n^2-h, where L is the transported first part.  Since L<=r<n,
the parameter is nonnegative on the whole high region.  Nevertheless, staircase
containment requires h >= (n-1)^2, whereas high h is at most
2n-1; hence every high target leaves the staircase for n>=4, conditionally on
C002 for the source exponent.  One-part sources and the new two-part family
(a,m) have exact closed targets and fitting thresholds.  No target is read.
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
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "活动弦共轭运输.json"


class VerificationError(ValueError):
    """An active-coordinate, conjugate-transport, or witness check failed."""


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


def conjugate(partition: Partition) -> Partition:
    """Return the ordinary conjugate, with explicit involution/size checks."""
    validate_partition(partition)
    result = haa.conjugate(partition)
    require(sum(result) == sum(partition), (partition, result, "conjugate size"))
    require(haa.conjugate(result) == partition, (partition, result, "conjugate involution"))
    return result


def active_conjugate_mate(n: int, partition: Partition) -> dict:
    """Transport the active lambda by conjugation and compute the forced target.

    The source high exponent alpha is conditional on C002 except in separately
    labelled longest-string certificates.  Target construction itself is a
    target-independent Sylvester/active-coordinate calculation.
    """
    validate_high_partition(n, partition)
    size = sum(partition)
    alpha = haa.alternating_sum(partition)
    lam, k = sam.active_pair_from_strict(partition)
    transported = conjugate(lam)
    r = sum(lam)
    lambda_first = lam[0] if lam else 0
    ell = transported[0] if transported else 0
    require(ell == len(lam), (partition, lam, transported, "conjugate first part"))
    require(r < n, (n, partition, lam, r, "high active size"))
    target_k = n * n - size - ell
    lower_bound = (n - 1) * (n - 2)
    if n >= 2:
        require(target_k >= lower_bound >= 0,
                (n, partition, target_k, lower_bound, "nonnegative high target k"))
    else:
        require(target_k >= 0, (n, partition, target_k))

    theta = haa.odd_from_active_pair(transported, target_k)
    target = haa.sylvester_image(theta)
    target_alpha = n * n - size
    require(sum(target) == n * n - alpha,
            (n, partition, target, "conjugate target size"))
    require(haa.alternating_sum(target) == target_alpha,
            (n, partition, target, "conjugate target alternating sum"))
    require(haa.active_pair_from_odd(theta) == (transported, target_k),
            (n, partition, theta, "target active pair"))
    target_fits = gsp.elo.shifted_cells(target) <= gsp.transformed_triangle(n)
    bound_value = size
    bound_satisfied = bound_value >= (n - 1) ** 2
    if target_fits:
        require(bound_satisfied, (n, partition, target, "necessary staircase bound"))
    if n >= 4:
        require(not bound_satisfied and not target_fits,
                (n, partition, target, "universal high obstruction"))
    return {
        "n": n,
        "partition": list(partition),
        "size": size,
        "alternating_sum": alpha,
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
        "target_alternating_sum": haa.alternating_sum(target),
        "target_fits_staircase": target_fits,
        "required_target_size": n * n - alpha,
        "staircase_bound_value_h": bound_value,
        "staircase_bound_threshold": (n - 1) ** 2,
        "staircase_necessary_bound_satisfied": bound_satisfied,
        "source_high_alpha_value_conditional_on_C002": True,
    }


def one_part_certificate(n: int, a: int) -> dict:
    """Exact conjugate mate of mu=(a), including the empty a=0 case."""
    validate_order(n)
    require(type(a) is int and 0 <= a < 2 * n, (n, a))
    source: Partition = () if a == 0 else (a,)
    source_theta = haa.odd_from_active_pair((), a)
    require(haa.sylvester_image(source_theta) == source, (n, a, source_theta))
    target_k = n * n - a
    target_size = target_k
    target: Partition = () if target_size == 0 else (target_size,)
    threshold = (n - 1) ** 2
    # The Sylvester image of 1^(N-a) is proved in Section 109.  Replay the
    # general algorithm at the audited low orders, then use that closed formula
    # instead of repeatedly allocating a partition with O(n^2) ones.
    target_fits = target_size <= 2 * n - 1
    if n <= 7:
        algorithm_target = haa.sylvester_image(haa.odd_from_active_pair((), target_k))
        require(algorithm_target == target, (n, a, algorithm_target, target))
        algorithm_fits = (gsp.elo.shifted_cells(target) <=
                          gsp.transformed_triangle(n))
        require(algorithm_fits == target_fits, (n, a, target, algorithm_fits))
        row = active_conjugate_mate(n, source)
        require(row["target_partition"] == list(target) and
                row["required_target_k"] == target_k and
                row["target_fits_staircase"] == target_fits,
                (n, a, row, "one-part general/closed formula mismatch"))
    require(target_fits == (a >= threshold), (n, a, target, target_fits, threshold))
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
        "target_alternating_sum": haa.alternating_sum(target),
        "fitting_threshold_a": threshold,
        "target_fits_staircase": target_fits,
        "is_unconditional_longest_string_obstruction":
            (a == 0 and n >= 2) or (a in (1, 2) and n >= 3),
    }


def one_part_order_certificate(n: int) -> dict:
    """Check the complete one-part high family at one order, store its summary."""
    validate_order(n)
    rows = [one_part_certificate(n, a) for a in range(2 * n)]
    fitting = [row["a"] for row in rows if row["target_fits_staircase"]]
    return {
        "n": n,
        "records_checked": len(rows),
        "a_range": [0, 2 * n - 1],
        "target_formula": "(n^2-a), omitting the zero part",
        "fitting_threshold_a": (n - 1) ** 2,
        "fitting_a_values": fitting,
        "all_targets_match_closed_formula": True,
        "all_fitting_decisions_match_threshold": True,
        "fitting_requires_order_at_most_three": not fitting or n <= 3,
    }


def two_part_certificate(n: int, a: int, m: int) -> dict:
    """New prediction: exact conjugate mate of the two-part source (a,m)."""
    validate_order(n)
    require(type(a) is int and type(m) is int, (n, a, m))
    require(m >= 1 and a > m and a + m < 2 * n, (n, a, m))
    source: Partition = (a, m)
    source_lambda: Partition = (1,) * m
    source_k = a - m - 1
    source_theta = haa.odd_from_active_pair(source_lambda, source_k)
    require(source_theta == (2 * m + 1,) + (1,) * source_k,
            (n, a, m, source_theta, "source odd form"))
    require(haa.sylvester_image(source_theta) == source,
            (n, a, m, source_theta, "Sylvester (2m+1,1^k)"))
    transported = conjugate(source_lambda)
    require(transported == (m,), (n, a, m, transported))
    target_k = n * n - a - 2 * m
    general_lower_bound = (n - 1) * (n - 2)
    require(target_k >= general_lower_bound >= 0,
            (n, a, m, target_k, general_lower_bound))
    target_theta = haa.odd_from_active_pair(transported, target_k)
    require(target_theta == (3,) * m + (1,) * target_k,
            (n, a, m, target_theta, "target odd form"))
    target = haa.sylvester_image(target_theta)
    expected = tuple(part for part in
                     (n * n - a - m + 1, m, m - 1) if part)
    require(target == expected, (n, a, m, target, expected, "two-part target"))
    require(sum(target) == n * n - (a - m) and
            haa.alternating_sum(target) == n * n - a - m,
            (n, a, m, target, "two-part size/alpha"))
    target_fits = gsp.elo.shifted_cells(target) <= gsp.transformed_triangle(n)
    threshold = (n - 1) ** 2 - m + 1
    require(target_fits == (a >= threshold),
            (n, a, m, target, target_fits, threshold, "two-part fitting threshold"))
    # The two tail rows fit automatically in the legal high domain.  Thus the
    # first-row inequality is not merely necessary for this explicit family.
    require(m <= n - 1 and (m < 2 or n >= 3), (n, a, m, "tail domain"))
    if target_fits:
        require(n in (2, 3), (n, a, m, target, "two-part fitting order"))
    if n <= 7:
        row = active_conjugate_mate(n, source)
        require(row["target_partition"] == list(target) and
                row["required_target_k"] == target_k and
                row["target_fits_staircase"] == target_fits,
                (n, a, m, row, "two-part general/closed formula mismatch"))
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
        "target_alternating_sum": haa.alternating_sum(target),
        "fitting_threshold_a": threshold,
        "target_fits_staircase": target_fits,
        "tail_rows_fit_automatically": True,
        "fitting_possible_only_at_orders_two_and_three": True,
    }


def nonnegative_high_certificate(n: int) -> dict:
    """Prove nonnegativity for every size-preserving active reallocation."""
    validate_order(n)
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


def universal_high_certificate(n: int) -> dict:
    """Prove the all-high staircase obstruction for n>=4, conditional on C002."""
    validate_order(n)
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


def verify_order(n: int) -> dict:
    records = [active_conjugate_mate(n, mu) for mu in sam.fitted_high_partitions(n)]
    expected = sum(gsp.elo.distinct_partition_counts(2 * n - 1))
    require(len(records) == expected, (n, len(records), expected))
    require(all(row["target_k_is_nonnegative"] for row in records), n)
    if n >= 4:
        require(not any(row["target_fits_staircase"] for row in records), n)
    return {
        "n": n,
        "high_partitions_checked": len(records),
        "negative_target_k_records": sum(row["required_target_k"] < 0 for row in records),
        "nonnegative_target_k_records": sum(row["required_target_k"] >= 0 for row in records),
        "targets_fitting_staircase": sum(row["target_fits_staircase"] for row in records),
        "necessary_bound_satisfied_records":
            sum(row["staircase_necessary_bound_satisfied"] for row in records),
        "bound_satisfied_but_unfit_records":
            sum(row["staircase_necessary_bound_satisfied"] and
                not row["target_fits_staircase"] for row in records),
        "all_high_target_k_nonnegative": True,
        "all_high_terms_obstructed": n >= 4,
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    records = [active_conjugate_mate(n, mu)
               for n in range(1, max_n + 1) for mu in sam.fitted_high_partitions(n)]
    nonnegative = [nonnegative_high_certificate(n) for n in range(2, 101)]
    universal = [universal_high_certificate(n) for n in range(4, 101)]
    one_part_orders = [one_part_order_certificate(n) for n in range(1, 101)]
    unconditional = ([one_part_certificate(n, 0) for n in range(2, 101)] +
                     [one_part_certificate(n, a) for a in (1, 2)
                      for n in range(3, 101)])
    require(all(row["is_unconditional_longest_string_obstruction"] and
                not row["target_fits_staircase"] for row in unconditional),
            "unconditional longest-string obstructions")
    two_part = [two_part_certificate(n, a, m)
                for n in range(2, 21) for m in range(1, n)
                for a in range(m + 1, 2 * n - m)]
    require(all(row["target_k_is_nonnegative"] if "target_k_is_nonnegative" in row
                else row["required_target_k"] >= 0 for row in two_part),
            "two-part nonnegative k")
    require(sum(row["target_fits_staircase"] for row in two_part) == 3,
            "two-part low-order fitting records")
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
        "nonnegative_high_certificates": nonnegative,
        "universal_high_certificates": universal,
        "one_part_order_certificates": one_part_orders,
        "unconditional_longest_string_records": unconditional,
        "two_part_prediction_records": two_part,
        "summary": {
            "orders_enumerated": [1, max_n],
            "high_partitions_checked": sum(row["high_partitions_checked"] for row in orders),
            "negative_target_k_records": sum(row["negative_target_k_records"] for row in orders),
            "nonnegative_target_k_records": sum(row["nonnegative_target_k_records"] for row in orders),
            "targets_fitting_staircase": sum(row["targets_fitting_staircase"] for row in orders),
            "low_order_fitting_counts": [row["targets_fitting_staircase"] for row in orders[:3]],
            "bound_satisfied_but_unfit_records":
                sum(row["bound_satisfied_but_unfit_records"] for row in orders),
            "nonnegative_high_formula_orders": len(nonnegative),
            "universal_high_formula_orders": len(universal),
            "one_part_formula_orders": len(one_part_orders),
            "unconditional_longest_string_obstructions": len(unconditional),
            "new_two_part_prediction_records": len(two_part),
            "two_part_low_order_fitting_records":
                sum(row["target_fits_staircase"] for row in two_part),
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
