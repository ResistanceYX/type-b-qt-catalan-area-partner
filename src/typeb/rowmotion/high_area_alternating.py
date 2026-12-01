#!/usr/bin/env python3
"""Round 57: high-area alternating sum and its Sylvester/string refinement.

For a strict partition mu, write alpha(mu)=mu_1-mu_2+mu_3-... .
The high-area candidate at depth h is q^(N-h) t^alpha(mu), where mu is the
root-filter strict partition from Section 61.  The construction reads no target.

Three generating expansions are checked independently: strict partitions by
(size,alternating sum), odd partitions by (size,length), and active strings
indexed by ordinary partitions.  The general proof uses Sylvester's classical
bijection and its length/alternating-sum preservation.  Finite checks are not
advertised as the source of that general theorem.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import top_depth_parity as tdp

Partition = tuple[int, ...]


class VerificationError(ValueError):
    """An alternating-sum, Sylvester, or sharpness certificate failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def validate_partition(partition: Partition, *, strict: bool = False,
                       odd: bool = False) -> None:
    require(isinstance(partition, tuple), partition)
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(partition[i] >= partition[i + 1]
                for i in range(len(partition) - 1)), partition)
    if strict:
        require(all(partition[i] > partition[i + 1]
                    for i in range(len(partition) - 1)), partition)
    if odd:
        require(all(part % 2 for part in partition), partition)


def alternating_sum(partition: Partition) -> int:
    validate_partition(partition, strict=True)
    return sum(partition[0::2]) - sum(partition[1::2])


def odd_even_sums(partition: Partition) -> tuple[int, int]:
    """Return (odd-position sum c, even-position sum r); alpha=c-r."""
    validate_partition(partition, strict=True)
    c = sum(partition[0::2])
    r = sum(partition[1::2])
    require(c > r or not partition, partition)
    require(sum(partition) == c + r and alternating_sum(partition) == c - r,
            partition)
    return c, r


def conjugate(partition: Partition) -> Partition:
    validate_partition(partition)
    return tuple(sum(part >= column for part in partition)
                 for column in range(1, (partition[0] if partition else 0) + 1))


def sylvester_image(odd_partition: Partition) -> Partition:
    """Classical Sylvester map, in the conjugate-index formula.

    This is an independent finite implementation of the cited general theorem,
    not a numerical definition of the alternating-sum candidate.
    """
    theta = odd_partition
    validate_partition(theta, odd=True)
    if not theta:
        return ()
    d = 0
    for j, part in enumerate(theta, 1):
        if part >= 2 * j - 1:
            d = j
        else:
            break
    require(d >= 1, theta)
    epsilon = int(theta[d - 1] == 2 * d - 1)
    transposed = conjugate(theta)

    def conjugate_part(k: int) -> int:
        return transposed[k - 1] if 1 <= k <= len(transposed) else 0

    image = []
    for j in range(1, d + 1):
        image.append((theta[j - 1] + 1) // 2
                     + conjugate_part(2 * j - 1) - 2 * j + 1)
        if j <= d - epsilon:
            image.append((theta[j - 1] - 1) // 2
                         + conjugate_part(2 * j + 1) - 2 * j + 1)
    result = tuple(image)
    validate_partition(result, strict=True)
    require(sum(result) == sum(theta), (theta, result))
    require(alternating_sum(result) == len(theta), (theta, result))
    return result


def active_pair_from_odd(odd_partition: Partition) -> tuple[Partition, int]:
    """Send odd theta to (lambda,k), with lambda the conjugate of halved non-1s."""
    theta = odd_partition
    validate_partition(theta, odd=True)
    k = sum(part == 1 for part in theta)
    nu = tuple((part - 1) // 2 for part in theta if part != 1)
    validate_partition(nu)
    lam = conjugate(nu)
    require(conjugate(lam) == nu, (theta, lam, nu))
    require(sum(theta) == 2 * sum(lam) + (lam[0] if lam else 0) + k,
            (theta, lam, k))
    require(len(theta) == (lam[0] if lam else 0) + k, (theta, lam, k))
    return lam, k


def odd_from_active_pair(lam: Partition, k: int) -> Partition:
    validate_partition(lam)
    require(type(k) is int and k >= 0, k)
    nu = conjugate(lam)
    parts = [2 * part + 1 for part in nu] + [1] * k
    result = tuple(sorted(parts, reverse=True))
    validate_partition(result, odd=True)
    require(active_pair_from_odd(result) == (lam, k), (lam, k, result))
    return result


def strict_terms(max_h: int) -> collections.Counter:
    """Terms (h,alpha), independently generated from strict partitions."""
    require(type(max_h) is int and 0 <= max_h <= 24, max_h)
    out = collections.Counter()
    for h in range(max_h):
        for partition in elo.strict_partitions(h):
            out[(h, alternating_sum(partition))] += 1
    return out


def odd_terms(max_h: int) -> collections.Counter:
    """Terms (h,length), independently generated from all odd partitions."""
    require(type(max_h) is int and 0 <= max_h <= 24, max_h)
    out = collections.Counter()
    for h in range(max_h):
        for partition in research.partitions(h):
            if all(part % 2 for part in partition):
                validate_partition(partition, odd=True)
                out[(h, len(partition))] += 1
    return out


def active_string_terms(max_h: int) -> collections.Counter:
    """High terms of the ordinary-partition string array, without targets."""
    require(type(max_h) is int and 0 <= max_h <= 24, max_h)
    out = collections.Counter()
    for size in range(max_h // 2 + 1):
        for lam in research.partitions(size):
            largest = lam[0] if lam else 0
            entry_depth = 2 * size + largest
            for h in range(entry_depth, max_h):
                k = h - entry_depth
                require(h - 2 * size == largest + k, (lam, h))
                out[(h, largest + k)] += 1
    return out


def sorted_terms(terms: collections.Counter) -> list[list[int]]:
    return [[h, s, terms[(h, s)]] for h, s in sorted(terms) if terms[(h, s)]]


def high_terms_from_family(n: int, support: list[list[int]]) -> collections.Counter:
    """Restrict an explicit string-parameter family to 0<=h<2n."""
    validate_order(n)
    N = n * n
    out = collections.Counter()
    for record in support:
        kappa, u, v, multiplicity = record
        checked = tdp.string_record(n, "high-term replay", kappa, u, v)
        require(multiplicity > 0, record)
        for h in range(v, min(N - u, 2 * n - 1) + 1):
            require(checked["m"] <= N - h <= checked["top_area"], (n, h, record))
            out[(h, h - 2 * (kappa - u))] += multiplicity
    return out


def verify_identity(max_h: int = 16) -> dict:
    """Finite, independent replay of the general Sylvester/string identity."""
    require(type(max_h) is int and 8 <= max_h <= 20, max_h)
    strict = strict_terms(max_h)
    odd = odd_terms(max_h)
    strings = active_string_terms(max_h)
    require(strict == odd == strings, "three high-term expansions differ")
    strict_counts = []
    entry_counts = [0] * max_h
    sylvester_pairs = 0
    for h in range(max_h):
        strict_partitions = set(elo.strict_partitions(h))
        odd_partitions = [p for p in research.partitions(h)
                          if all(part % 2 for part in p)]
        images = [sylvester_image(theta) for theta in odd_partitions]
        require(len(images) == len(set(images)), (h, "Sylvester noninjectivity"))
        require(set(images) == strict_partitions, (h, "Sylvester image mismatch"))
        for theta, image in zip(odd_partitions, images):
            lam, k = active_pair_from_odd(theta)
            require(odd_from_active_pair(lam, k) == theta, (h, theta))
            require(sum(image) == 2 * sum(lam) + (lam[0] if lam else 0) + k,
                    (h, theta, image, lam, k))
            require(alternating_sum(image) == (lam[0] if lam else 0) + k,
                    (h, theta, image, lam, k))
            sylvester_pairs += 1
        strict_counts.append(len(strict_partitions))
    for size in range(max_h // 2 + 1):
        for lam in research.partitions(size):
            entry = 2 * size + (lam[0] if lam else 0)
            if entry < max_h:
                entry_counts[entry] += 1
    differences = [strict_counts[0]] + [strict_counts[h] - strict_counts[h - 1]
                                        for h in range(1, max_h)]
    require(entry_counts == differences, (entry_counts, differences))
    return {
        "coefficient_range": [0, max_h - 1],
        "strict_partition_counts": strict_counts,
        "active_string_entry_counts": entry_counts,
        "entry_count_is_strict_count_difference": True,
        "sylvester_bijections_checked": max_h,
        "odd_strict_pairs_checked": sylvester_pairs,
        "high_terms_checked": sum(strict.values()),
        "three_expansions_equal": True,
        "finite_checks_are_not_general_proof": True,
        "target_file_read": False,
    }


def forced_prefix(n: int) -> dict:
    """Translate Section 62's forced strings into alternating-sum high terms."""
    validate_order(n)
    limit = 7 if n % 2 else 5
    forced_terms = collections.Counter()
    sources = []
    for row in tdp.forced_strings(n):
        kappa, u, v = row["kappa"], row["u"], row["v"]
        r = kappa - u
        require(r >= 0 and v <= limit, (n, row))
        sources.append({"label": row["label"], "even_position_sum_r": r,
                        "entry_depth_v": v, "entry_alternating_sum": v - 2 * r})
        for h in range(v, limit + 1):
            require(h < 2 * n and u <= n * n - h, (n, h, row))
            forced_terms[(h, h - 2 * r)] += 1
    candidate = collections.Counter({key: value for key, value in strict_terms(limit + 1).items()
                                     if key[0] <= limit})
    require(forced_terms == candidate, (n, "forced terms differ from alternating sum"))
    return {
        "n": n,
        "forced_through_depth": limit,
        "forced_string_sources": sources,
        "forced_high_terms": sorted_terms(forced_terms),
        "distinct_high_term_positions": len(forced_terms),
        "high_path_terms_with_multiplicity": sum(forced_terms.values()),
        "forced_terms_equal_alternating_sum": True,
        "pointwise_path_assignment_is_not_forced_by_parameter_counts": True,
        "target_file_read": False,
    }


def verify_sharpness(n: int) -> dict:
    """A full feasible family not equal to alternating sum at the next layer."""
    require(n in (7, 8), n)
    if n == 7:
        family = tdp.BASE_N7
        family_name = "round56_n7_base"
        proved_through = 7
    else:
        family = tdp.apply_trade(tdp.BASE_N8, tdp.TRADE_N8)
        family_name = "round56_n8_alternative"
        proved_through = 5
    expected = tdp.requirements(n)
    require(tdp.family_marginals(n, family) == expected,
            (n, "sharpness family fails full area/diagonal equations"))
    high = high_terms_from_family(n, family)
    candidate = strict_terms(2 * n)
    for h in range(proved_through + 1):
        for s in range(h + 1):
            require(high[(h, s)] == candidate[(h, s)], (n, h, s))
    first = proved_through + 1
    differences = [[first, s, high[(first, s)], candidate[(first, s)]]
                   for s in range(n * n + 1)
                   if high[(first, s)] != candidate[(first, s)]]
    require(differences, (n, "no next-layer difference"))
    return {
        "n": n,
        "feasible_family": family_name,
        "model": "full area marginal and all Gaussian diagonal differences",
        "full_marginals_reverified": True,
        "matches_alternating_sum_through_depth": proved_through,
        "first_difference_depth": first,
        "first_difference_h_s_feasible_candidate": differences,
        "conclusion": "the two specializations do not force alternating sum at the next layer",
        "path_level_saturated_chain_realization_claimed": False,
        "target_file_read": False,
    }


def path_regression(max_n: int = 9) -> dict:
    """Check actual high-area paths against the active-string expansion."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    rows = []
    total_paths = 0
    total_high_paths = 0
    for n in range(5, max_n + 1):
        N = n * n
        observed = collections.Counter()
        paths = research.enumerate_paths(n)
        require(len(paths) == math.comb(2 * n, n), n)
        for word in paths:
            h = N - research.area(word)
            if h >= 2 * n:
                continue
            partition = elo.root_filter_partition(n, word)
            require(sum(partition) == h, (n, word, partition, h))
            c, r = odd_even_sums(partition)
            require(c + r == h, (n, word))
            observed[(h, c - r)] += 1
        expected = active_string_terms(2 * n)
        require(observed == expected, (n, "path/string high-term mismatch"))
        rows.append({"n": n, "paths_checked": len(paths),
                     "high_area_paths_checked": sum(observed.values()),
                     "maximum_depth": 2 * n - 1,
                     "path_terms_equal_active_string_terms": True})
        total_paths += len(paths)
        total_high_paths += sum(observed.values())
    return {
        "orders": rows,
        "paths_checked": total_paths,
        "high_area_paths_checked": total_high_paths,
        "finite_path_regressions_are_not_general_target_proof": True,
        "target_file_read": False,
    }


def build_analysis(max_n: int = 60, max_h: int = 16,
                   path_max_n: int = 9) -> dict:
    require(type(max_n) is int and 10 <= max_n <= 100, max_n)
    require(type(max_h) is int and 8 <= max_h <= 20, max_h)
    require(type(path_max_n) is int and 5 <= path_max_n <= 9, path_max_n)
    identity = verify_identity(max_h)
    orders = [forced_prefix(n) for n in range(5, max_n + 1)]
    order_count = max_n - 4
    odd_count = (max_n + 1) // 2 - 2
    return {
        "metadata": {
            "witness_kind": "high-area-alternating-sum-round57-v1",
            "round": 57,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "exploratory_saved_target_comparison_used": True,
            "exploratory_target_output_is_not_proof_input": True,
            "saved_target_direct_computation_orders": [5, 6],
            "saved_target_conditional_completion_orders": [7, 8, 9],
            "saved_target_agreement_is_not_an_arbitrary_order_theorem": True,
            "solver_used_by_build_or_verify": False,
            "external_combinatorial_input": "Sylvester odd/distinct bijection preserves length/alternating sum",
            "general_proof": "文档/定理/高位交错和与稳定弦.md",
            "candidate_statistic": "alternating sum of the high-area root-filter strict partition",
            "high_area_range": "0<=h<2n, area=N-h",
            "general_generating_identity_proved": True,
            "general_target_high_area_identity_proved": False,
            "stable_array_target_conjecture_proved": False,
            "pointwise_values_forced_by_parameter_counts": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "old_official_family_modified": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n, "max_h": max_h,
                       "path_max_n": path_max_n},
        "generating_identity": identity,
        "orders": orders,
        "path_regression": path_regression(path_max_n),
        "sharpness": [verify_sharpness(7), verify_sharpness(8)],
        "summary": {
            "orders_checked": [5, max_n],
            "orders_count": order_count,
            "odd_orders_count": odd_count,
            "all_order_forced_depth_range": "0<=h<=5 for all n>=5",
            "odd_order_forced_depth_range": "0<=h<=7 for odd n>=5",
            "all_order_forced_path_terms_with_multiplicity": 10 * order_count,
            "additional_odd_order_forced_path_terms_with_multiplicity": 9 * odd_count,
            "generating_identity_coefficients_checked": max_h,
            "sharpness_first_differences": {"7": 8, "8": 6},
            "entry_row_difference_formula_proved_for_defined_array": True,
            "entry_row_difference_formula_for_arbitrary_feasible_family": False,
            "target_coefficients_required": False,
            "general_target_high_area_identity_proved": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("max_n"), generation.get("max_h"),
                             generation.get("path_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=60)
    parser.add_argument("--max-h", type=int, default=16)
    parser.add_argument("--path-max-n", type=int, default=9)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n, args.max_h, args.path_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
