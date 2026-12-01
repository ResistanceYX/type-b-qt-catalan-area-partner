#!/usr/bin/env python3
"""Round 65: fixed alternating-sum slices and low-area defect propagation.

Extracting a fixed power of the alternating-sum variable from the proved
Sylvester/string identity gives

    sum_{alpha(mu)=a} u^(mu_2+mu_4+...) = product_{j=1}^a (1-u^j)^(-1).

Thus the coefficient at even-position sum r is the number of ordinary
partitions of r with parts at most a.  Under C002 and q,t symmetry this writes
the entire low-area angle explicitly.  The already forced high prefix also
proves unconditional low-area prefixes and propagates nonnegativity of every
integer size defect |mu|-2d through area H+2.

A separate staircase-row dynamic program counts every low-area fiber without
reading a target or enumerating all binomial(2n,n) paths.  It gives exact
residual counts, not residual exponents or pointwise path assignments.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from functools import lru_cache
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_two_conditional_spectrum as ats
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
VerificationError = haa.VerificationError
require = haa.require


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 2, n)


def validate_nonnegative(value: int, label: str) -> None:
    require(type(value) is int and value >= 0, (label, value))


@lru_cache(maxsize=None)
def bounded_part_count_table(max_part: int, max_size: int) -> tuple[int, ...]:
    """Partitions by size with each part at most max_part, including a=0."""
    validate_nonnegative(max_part, "max_part")
    validate_nonnegative(max_size, "max_size")
    counts = [0] * (max_size + 1)
    counts[0] = 1
    for part in range(1, max_part + 1):
        for size in range(part, max_size + 1):
            counts[size] += counts[size - part]
    return tuple(counts)


def bounded_part_count(max_part: int, size: int) -> int:
    validate_nonnegative(size, "size")
    return bounded_part_count_table(max_part, size)[size]


def fixed_alpha_count(alpha: int, even_sum: int) -> int:
    """Number of strict mu with alpha(mu)=alpha and even-position sum even_sum."""
    validate_nonnegative(alpha, "alpha")
    return bounded_part_count(alpha, even_sum)


def fixed_alpha_regression(max_size: int = 40) -> dict:
    """Finite replay of the general fixed-alpha product, without targets."""
    require(type(max_size) is int and 24 <= max_size <= 60, max_size)
    observed: collections.Counter = collections.Counter()
    sylvester_pairs = 0
    for size in range(max_size + 1):
        for partition in ats.strict_partitions_of_size(size):
            alpha = haa.alternating_sum(partition)
            even_sum = sum(partition[1::2])
            require(size == alpha + 2 * even_sum,
                    (size, partition, alpha, even_sum, "size/alpha/even sum"))
            observed[alpha, even_sum] += 1
        for odd in research.partitions(size):
            if not all(part % 2 for part in odd):
                continue
            image = haa.sylvester_image(odd)
            lam, k = haa.active_pair_from_odd(odd)
            alpha = haa.alternating_sum(image)
            even_sum = sum(image[1::2])
            largest = lam[0] if lam else 0
            require(largest + k == alpha and sum(lam) == even_sum,
                    (size, odd, image, lam, k, "fixed-alpha Sylvester slice"))
            require(largest <= alpha and k == alpha - largest,
                    (size, odd, image, lam, k, "largest-part bound"))
            sylvester_pairs += 1
    expected = {
        (alpha, even_sum): fixed_alpha_count(alpha, even_sum)
        for alpha in range(max_size + 1)
        for even_sum in range((max_size - alpha) // 2 + 1)
    }
    for key, value in expected.items():
        require(observed[key] == value, (key, observed[key], value,
                                         "fixed-alpha product coefficient"))
    for key, value in observed.items():
        require(expected.get(key, 0) == value, (key, value, "unexpected slice"))
    alpha_two_ok = all(
        fixed_alpha_count(2, r) == r // 2 + 1
        for r in range(max_size // 2 + 1)
    )
    require(alpha_two_ok, "the new product must recover Round 64")
    return {
        "maximum_strict_partition_size": max_size,
        "slice_positions_checked": len(expected),
        "strict_partitions_checked": sum(observed.values()),
        "sylvester_odd_strict_pairs_checked": sylvester_pairs,
        "ordinary_part_conjugation": "largest part at most a <-> every part at most a",
        "generating_function": "sum_{alpha(mu)=a} u^r(mu)=product_{j=1}^a(1-u^j)^(-1)",
        "alpha_zero_convention": "empty product; only (a,r)=(0,0) has coefficient one",
        "alpha_two_recovered": "1+u^2/((1-u)(1-u^2))=1/((1-u)(1-u^2))",
        "finite_checks_are_not_general_proof": True,
        "target_file_read": False,
    }


@lru_cache(maxsize=None)
def low_area_fiber_counts(n: int) -> tuple[int, ...]:
    """Return A_n(a) for 0<=a<2n by the truncated-staircase row DP.

    A strict partition fitting delta_n is read by nonempty row.  If p is the
    preceding part and the current cap is Delta, a new part p' satisfies
    1<=p'<=min(Delta,p-1) and adds Delta-p' to the deficit.  Stopping before
    row i omits a tail of size (n-i)^2.
    """
    validate_order(n)
    maximum = 2 * n - 1
    counts = [0] * (maximum + 1)
    states: dict[tuple[int, int], int] = {(2 * n, 0): 1}
    for row in range(n):
        cap = 2 * n - 1 - 2 * row
        tail = (n - row) ** 2
        for (previous, deficit), multiplicity in states.items():
            total = deficit + tail
            if total <= maximum:
                counts[total] += multiplicity
        following: collections.Counter = collections.Counter()
        for (previous, deficit), multiplicity in states.items():
            upper = min(cap, previous - 1)
            for part in range(1, upper + 1):
                new_deficit = deficit + cap - part
                if new_deficit <= maximum:
                    following[part, new_deficit] += multiplicity
        states = following
    for (_, deficit), multiplicity in states.items():
        if deficit <= maximum:
            counts[deficit] += multiplicity
    require(counts[0] == 1, (n, counts, "area zero"))
    require(counts[1] == n, (n, counts, "area one"))
    require(counts[2] == n * (n - 1) // 2, (n, counts, "area two"))
    return tuple(counts)


def path_fiber_regression(max_n: int = 8) -> dict:
    """Compare the row DP with direct path enumeration at small orders."""
    require(type(max_n) is int and 6 <= max_n <= 9, max_n)
    rows = []
    total_paths = 0
    for n in range(2, max_n + 1):
        actual: collections.Counter = collections.Counter(
            research.area(word) for word in research.enumerate_paths(n)
        )
        expected = low_area_fiber_counts(n)
        require(all(actual[a] == expected[a] for a in range(2 * n)),
                (n, "low-area DP differs from direct paths"))
        rows.append({
            "n": n,
            "paths_checked": sum(actual.values()),
            "areas_checked": [0, 2 * n - 1],
            "row_dp_equals_direct_area_counts": True,
        })
        total_paths += sum(actual.values())
    return {
        "orders": rows,
        "paths_checked": total_paths,
        "finite_path_checks_are_not_the_general_dp_proof": True,
        "target_file_read": False,
    }


def proved_high_depth(n: int) -> int:
    """Depth through which all high terms are already forced without C002."""
    validate_order(n)
    if n < 5:
        return 2
    return 7 if n % 2 else 5


def high_prefix_matches_fixed_alpha(n: int, depth: int) -> None:
    expected: collections.Counter = collections.Counter()
    for h in range(depth + 1):
        for alpha in range(h % 2, h + 1, 2):
            r = (h - alpha) // 2
            multiplicity = fixed_alpha_count(alpha, r)
            if multiplicity:
                expected[h, alpha] = multiplicity
    if n >= 5:
        prefix = haa.forced_prefix(n)
        require(prefix["forced_through_depth"] == depth,
                (n, depth, prefix["forced_through_depth"], "proved prefix"))
        actual = {(h, alpha): multiplicity
                  for h, alpha, multiplicity in prefix["forced_high_terms"]}
        require(not prefix["target_file_read"], "forced prefix read a target")
    else:
        # At h=0,1,2 there is one high-area path; the unique longest string
        # forces its exponent to be h.  No saved target is involved.
        actual = {(h, h): 1 for h in range(depth + 1)}
    require(actual == expected, (n, depth, actual, expected,
                                 "high prefix/fixed-alpha product"))


def defect_residual_bound(n: int, area: int, depth: int) -> tuple[int, int]:
    """Return residual d lower bound and s upper bound after a forced prefix."""
    maximum_r = (depth - area) // 2
    minimum_residual_d = maximum_r + 1
    maximum_residual_s = n * n - area - 2 * minimum_residual_d
    return minimum_residual_d, maximum_residual_s


def unconditional_low_area_certificate(n: int) -> dict:
    """Low-area coefficients and defect bounds from the proved high prefix."""
    validate_order(n)
    N = n * n
    depth = proved_high_depth(n)
    high_prefix_matches_fixed_alpha(n, depth)
    totals = low_area_fiber_counts(n)
    areas = []
    for area in range(depth + 1):
        maximum_r = (depth - area) // 2
        terms = []
        for r in range(maximum_r + 1):
            multiplicity = fixed_alpha_count(area, r)
            if multiplicity:
                terms.append({
                    "r": r,
                    "high_partition_size": area + 2 * r,
                    "low_exponent_after_symmetry": N - area - 2 * r,
                    "multiplicity": multiplicity,
                })
        forced_count = sum(row["multiplicity"] for row in terms)
        residual_count = totals[area] - forced_count
        require(residual_count >= 0, (n, area, totals[area], forced_count,
                                      "unconditional residual count"))
        minimum_d, maximum_s = defect_residual_bound(n, area, depth)
        areas.append({
            "area": area,
            "maximum_r_in_forced_prefix": maximum_r,
            "forced_terms": terms,
            "forced_term_count": forced_count,
            "area_path_count_from_row_dp": totals[area],
            "residual_term_count": residual_count,
            "residual_size_defects_at_least": minimum_d,
            "residual_exponents_at_most": maximum_s,
            "residual_bounds_apply_if_any": True,
            "residual_exponents_determined": False,
        })
    return {
        "n": n,
        "N": N,
        "proved_high_depth": depth,
        "high_prefix_source": ("unique longest string at h=0,1,2" if n < 5 else
                               "Theorem 63.3"),
        "uses_C002": False,
        "uses_saved_target_coefficients": False,
        "areas": areas,
        "integer_size_defect_nonnegative_proved_through_area": min(N, depth + 2),
        "nonnegativity_not_claimed_beyond_that_area": True,
        "defect_statements_assume_form": "s(mu)=|mu|-2d(mu), d integer-valued",
        "aggregate_terms_do_not_assign_individual_paths": True,
    }


def conditional_low_area_certificate(n: int) -> dict:
    """The entire C002/symmetry low-area angle and its exact residual counts."""
    validate_order(n)
    N = n * n
    totals = low_area_fiber_counts(n)
    areas = []
    for area in range(2 * n):
        maximum_r = n - 1 - area // 2
        require(maximum_r >= 0 and area + 2 * maximum_r < 2 * n,
                (n, area, maximum_r, "conditional r range"))
        terms = []
        for r in range(maximum_r + 1):
            multiplicity = fixed_alpha_count(area, r)
            if multiplicity:
                terms.append({
                    "r": r,
                    "high_partition_size": area + 2 * r,
                    "low_exponent_after_symmetry": N - area - 2 * r,
                    "multiplicity": multiplicity,
                })
        forced_count = sum(row["multiplicity"] for row in terms)
        residual_count = totals[area] - forced_count
        require(residual_count >= 0, (n, area, totals[area], forced_count,
                                      "conditional residual count"))
        minimum_d = maximum_r + 1
        maximum_s = N - area - 2 * minimum_d
        require(maximum_s == N - 2 * n - area % 2,
                (n, area, maximum_s, "conditional residual exponent bound"))
        areas.append({
            "area": area,
            "maximum_r_in_angle": maximum_r,
            "forced_terms": terms,
            "forced_term_count": forced_count,
            "area_path_count_from_row_dp": totals[area],
            "residual_term_count": residual_count,
            "residual_size_defects_at_least": minimum_d,
            "residual_exponents_at_most": maximum_s,
            "residual_bounds_apply_if_any": True,
            "residual_exponents_determined": False,
        })
    unconditional = unconditional_low_area_certificate(n)
    for base_area in unconditional["areas"]:
        extended_area = areas[base_area["area"]]
        extended = {(row["r"], row["low_exponent_after_symmetry"]): row["multiplicity"]
                    for row in extended_area["forced_terms"]}
        for row in base_area["forced_terms"]:
            key = row["r"], row["low_exponent_after_symmetry"]
            require(extended.get(key) == row["multiplicity"],
                    (n, base_area["area"], key, "unconditional/conditional prefix"))
        require(base_area["forced_term_count"] <= extended_area["forced_term_count"],
                (n, base_area["area"], "conditional prefix count"))
    if n >= 2:
        area_two = areas[2]
        require(area_two["forced_term_count"] == n * n // 4,
                (n, "Round-64 conditional forced count"))
        require(area_two["residual_term_count"] == (n - 1) ** 2 // 4,
                (n, "Round-64 conditional residual count"))
    return {
        "n": n,
        "N": N,
        "assumptions": ["C002 for every high depth 0<=h<2n",
                        "q,t symmetry", "a correct area partner"],
        "uses_C002": True,
        "uses_saved_target_coefficients": False,
        "areas": areas,
        "angle": "0<=area<2n and exponent>N-2n",
        "integer_size_defect_nonnegative_proved_through_area": min(N, 2 * n + 1),
        "defect_statements_assume_form": "s(mu)=|mu|-2d(mu), d integer-valued",
        "unconditionally_covered_high_depth": unconditional["proved_high_depth"],
        "unconditional_terms_are_an_initial_subsegment": True,
        "area_one_residual_term_count": areas[1]["residual_term_count"],
        "area_two_residual_term_count": areas[2]["residual_term_count"],
        "full_low_area_band_determined": False,
        "residual_exponents_determined": False,
        "aggregate_terms_do_not_assign_individual_paths": True,
    }


def target_audit(max_n: int = 9,
                 target_path: str | Path = "data/polynomials.json") -> dict:
    """Separate finite saved-target audit; never called by build or verify."""
    require(type(max_n) is int and 2 <= max_n <= 9, max_n)
    targets = research.load_targets(target_path)
    rows = []
    for n in range(2, max_n + 1):
        certificate = conditional_low_area_certificate(n)
        N = n * n
        expected_angle: collections.Counter = collections.Counter()
        for area_row in certificate["areas"]:
            for term in area_row["forced_terms"]:
                expected_angle[area_row["area"],
                               term["low_exponent_after_symmetry"]] += term["multiplicity"]
        actual_angle = collections.Counter({
            (area, exponent): multiplicity
            for (area, exponent), multiplicity in targets[n].items()
            if area < 2 * n and exponent > N - 2 * n
        })
        require(actual_angle == expected_angle,
                (n, "saved target differs in the conditional angle"))
        residual_total = 0
        for area_row in certificate["areas"]:
            area = area_row["area"]
            actual = collections.Counter({
                exponent: multiplicity
                for (a, exponent), multiplicity in targets[n].items()
                if a == area
            })
            require(sum(actual.values()) == area_row["area_path_count_from_row_dp"],
                    (n, area, "saved target/row-DP area total"))
            residual = actual.copy()
            for term in area_row["forced_terms"]:
                residual[term["low_exponent_after_symmetry"]] -= term["multiplicity"]
            require(all(value >= 0 for value in residual.values()),
                    (n, area, "negative saved residual"))
            residual = collections.Counter({key: value for key, value in residual.items()
                                            if value})
            require(sum(residual.values()) == area_row["residual_term_count"],
                    (n, area, "saved residual count"))
            if residual:
                require(max(residual) <= area_row["residual_exponents_at_most"],
                        (n, area, max(residual), "saved residual exponent bound"))
            residual_total += sum(residual.values())
        rows.append({
            "n": n,
            "saved_target_status": ("saved direct output with D001 provenance limits"
                                    if n <= 6 else "conditional SL2-string completion"),
            "angle_positions_checked": len(expected_angle),
            "angle_terms_checked": sum(expected_angle.values()),
            "all_saved_angle_terms_match_fixed_alpha_product": True,
            "residual_terms_checked_across_angle_areas": residual_total,
            "row_dp_area_totals_match_saved_target": True,
        })
    return {
        "orders": rows,
        "target_file_read": True,
        "target_used_only_for_finite_audit": True,
        "not_called_by_build_analysis_or_verify_witness": True,
        "saved_target_provenance_not_independently_recomputed": True,
        "orders_7_through_9_remain_conditional": True,
        "C002_not_proved_by_this_audit": True,
    }


def build_analysis(max_size: int = 40, max_n: int = 40,
                   path_max_n: int = 8) -> dict:
    """Build the deterministic Round-65 witness without targets or solvers."""
    require(type(max_size) is int and 24 <= max_size <= 60, max_size)
    require(type(max_n) is int and 5 <= max_n <= 60, max_n)
    require(type(path_max_n) is int and 6 <= path_max_n <= 9, path_max_n)
    regression = fixed_alpha_regression(max_size)
    path_regression = path_fiber_regression(path_max_n)
    unconditional = [unconditional_low_area_certificate(n)
                     for n in range(2, max_n + 1)]
    conditional = [conditional_low_area_certificate(n)
                   for n in range(2, max_n + 1)]
    for base, extended in zip(unconditional, conditional):
        require(base["n"] == extended["n"], "order mismatch")
        require(base["integer_size_defect_nonnegative_proved_through_area"]
                <= extended["integer_size_defect_nonnegative_proved_through_area"],
                (base["n"], "conditional nonnegativity must contain base range"))
    sharpness = haa.verify_sharpness(8)
    require(sharpness["first_difference_depth"] == 6
            and not sharpness["path_level_saturated_chain_realization_claimed"],
            "even-order sharpness boundary")
    require(all(row["area_one_residual_term_count"] == 0 for row in conditional),
            "C002 must determine the full area-one spectrum")
    require(all(row["unconditional_terms_are_an_initial_subsegment"]
                for row in conditional), "unconditional/conditional nesting")
    unconditional_rows = sum(len(row["areas"]) for row in unconditional)
    unconditional_terms = sum(
        len(area["forced_terms"]) for row in unconditional for area in row["areas"]
    )
    conditional_rows = sum(len(row["areas"]) for row in conditional)
    conditional_terms = sum(
        len(area["forced_terms"]) for row in conditional for area in row["areas"]
    )
    return {
        "metadata": {
            "witness_kind": "fixed-alpha-low-area-round65-v1",
            "round": 65,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/固定交错和切片与低面积亏量.md",
            "fixed_alpha_product_proved": True,
            "low_area_row_dp_proved": True,
            "unconditional_low_area_prefix_proved": True,
            "unconditional_defect_nonnegative_through_H_plus_2_proved": True,
            "conditional_entire_low_area_angle_proved": True,
            "conditional_theorems_assume_C002_and_qt_symmetry": True,
            "C002_proved": False,
            "even_order_h6_forced_by_current_specializations": False,
            "even_order_h6_actual_target_refuted": False,
            "residual_exponents_determined": False,
            "pointwise_symmetry_involution_constructed": False,
            "aggregate_terms_assigned_to_individual_paths": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "strict_partition_max_size": max_size,
            "orders": [2, max_n],
            "direct_path_max_n": path_max_n,
            "even_order_sharpness_order": 8,
        },
        "general_formulas": {
            "fixed_alpha_product": "G_a(u)=sum_{alpha(mu)=a}u^r(mu)=product_{j=1}^a(1-u^j)^(-1)",
            "coefficient": "p_{parts<=a}(r), equivalently ordinary lambda with lambda_1<=a",
            "size_parity": "|mu|=a+2r",
            "unconditional_H": "H=2 for n=2,3,4; H=5 for even n>=5; H=7 for odd n>=5",
            "unconditional_coefficients": "for a<=H and 0<=r<=floor((H-a)/2), [q^a t^(N-a-2r)]=p_{parts<=a}(r)",
            "unconditional_nonnegative_defects": "integer size defect d>=0 through area min(N,H+2)",
            "unconditional_residual_defects": "for a<=H, residual d>=floor((H-a)/2)+1",
            "conditional_coefficients": "for 0<=a<2n and 0<=r<=n-1-floor(a/2), coefficient=p_{parts<=a}(r)",
            "conditional_residual_defects": "residual d>=n-floor(a/2); residual exponent<=N-2n-(a mod 2)",
            "conditional_nonnegative_defects": "under C002, d>=0 through area min(N,2n+1)",
            "row_dp_tail": "stopping before row i adds omitted tail size (n-i)^2",
            "residual_count": "A_n(a)-sum_r p_{parts<=a}(r), with A_n(a) computed by the proved row DP",
        },
        "fixed_alpha_regression": regression,
        "path_fiber_regression": path_regression,
        "unconditional_low_area_certificates": unconditional,
        "conditional_low_area_certificates": conditional,
        "even_order_sharpness": sharpness,
        "summary": {
            "strict_partition_sizes_checked": [0, max_size],
            "fixed_alpha_slice_positions_checked": regression["slice_positions_checked"],
            "sylvester_pairs_checked": regression["sylvester_odd_strict_pairs_checked"],
            "direct_path_orders_checked": [2, path_max_n],
            "direct_paths_checked": path_regression["paths_checked"],
            "orders_checked": [2, max_n],
            "unconditional_area_rows_checked": unconditional_rows,
            "unconditional_forced_terms_checked": unconditional_terms,
            "conditional_area_rows_checked": conditional_rows,
            "conditional_forced_terms_checked": conditional_terms,
            "conditional_area_one_is_complete": True,
            "conditional_area_two_residual_count": "floor((n-1)^2/4)",
            "even_order_h6_remains_unforced": True,
            "residual_counts_computed_without_targets": True,
            "residual_exponents_not_determined": True,
            "target_audit_in_this_witness": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(
        generation.get("strict_partition_max_size"),
        generation.get("orders", [None, None])[1],
        generation.get("direct_path_max_n"),
    )
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-size", type=int, default=40)
    parser.add_argument("--max-n", type=int, default=40)
    parser.add_argument("--path-max-n", type=int, default=8)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--target-audit", action="store_true")
    parser.add_argument("--target-audit-max-n", type=int, default=9)
    parser.add_argument("--target-path", default="data/polynomials.json")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.target_audit:
        print(json.dumps(target_audit(args.target_audit_max_n, args.target_path),
                         ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_size, args.max_n, args.path_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
