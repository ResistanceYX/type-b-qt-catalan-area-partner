#!/usr/bin/env python3
"""Round 64: alternating sum two and the conditional area-two spectrum.

Pairing successive parts gives a complete four-family classification of strict
partitions with alternating sum two.  Such a partition has even size 2k and
there are exactly floor((k+1)/2) of them.  Assuming C002 and q,t symmetry, the
high-area terms with second exponent two force, at area two, exponent N-2k with
that multiplicity for 1<=k<n.  Equivalently, a correct statistic |mu|-2d must
have defect k-1 with the same multiplicity on the double-corner fiber.

Before the conditional extension, already forced high-area terms prove without
C002 that defects zero and one each occur once for every n>=5; odd orders also
force exactly two copies of defect two.  The full conditional argument does not
determine the residual area-two exponents for n>=3.  Under C002 there are
floor((n-1)^2/4) residual paths; their exponents are at most N-2n, or their
integer size defects are at least n-1.  The old named candidates are compared
only as a conditional diagnostic; their unconditional global exclusion was
already proved in earlier rounds.  The main build and verifier read no saved
target and use no solver.  A separately named finite target audit is provided.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
VerificationError = bco.VerificationError
require = bco.require
RULES = bco.RULES


def validate_order(n: int, minimum: int = 2) -> None:
    require(type(n) is int and type(minimum) is int and n >= minimum,
            (n, minimum))


def validate_size(size: int) -> None:
    require(type(size) is int and size >= 0, size)


def alpha_two_records(k: int) -> list[dict]:
    """Return the four-family classification at size 2k, with k>=1."""
    require(type(k) is int and k >= 1, k)
    records: list[dict] = []
    if k == 1:
        records.append({"family": "singleton", "parameters": [],
                        "partition": [2]})
    if k >= 2:
        records.append({"family": "two_part", "parameters": [k - 1],
                        "partition": [k + 1, k - 1]})
    if k >= 3:
        records.append({"family": "three_part", "parameters": [k - 1],
                        "partition": [k, k - 1, 1]})
    if k >= 5:
        for b in range(1, (k - 3) // 2 + 1):
            a = k - 1 - b
            records.append({"family": "four_part", "parameters": [a, b],
                            "partition": [a + 1, a, b + 1, b]})
    partitions = [tuple(row["partition"]) for row in records]
    for row in records:
        partition = tuple(row["partition"])
        haa.validate_partition(partition, strict=True)
        require(sum(partition) == 2 * k, (k, partition, "size"))
        require(haa.alternating_sum(partition) == 2,
                (k, partition, "alternating sum"))
    require(len(partitions) == len(set(partitions)), (k, "duplicate family member"))
    require(len(records) == (k + 1) // 2,
            (k, len(records), (k + 1) // 2, "closed count"))
    return records


def alpha_two_partitions_of_size(size: int) -> list[Partition]:
    """Closed list of strict partitions of the given size and alpha two."""
    validate_size(size)
    if size == 0 or size % 2:
        return []
    return [tuple(row["partition"]) for row in alpha_two_records(size // 2)]


def strict_partitions_of_size(size: int) -> list[Partition]:
    """Independent exhaustive generator used only for finite classification checks."""
    validate_size(size)
    if size == 0:
        return [()]
    out: list[Partition] = []

    def visit(remaining: int, upper: int, prefix: list[int]) -> None:
        if remaining == 0:
            out.append(tuple(prefix))
            return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part - 1, prefix + [part])

    visit(size, size, [])
    return out


def classification_regression(max_size: int = 60) -> dict:
    """Compare the closed classification with direct enumeration through max_size."""
    require(type(max_size) is int and 12 <= max_size <= 80, max_size)
    rows = []
    total = 0
    for size in range(max_size + 1):
        actual = [partition for partition in strict_partitions_of_size(size)
                  if haa.alternating_sum(partition) == 2]
        closed = alpha_two_partitions_of_size(size)
        require(set(actual) == set(closed) and len(actual) == len(closed),
                (size, actual, closed, "alpha-two classification"))
        if size == 0 or size % 2:
            require(not closed, (size, "odd or zero size must be empty"))
        else:
            require(len(closed) == (size // 2 + 1) // 2,
                    (size, len(closed), "floor count"))
        total += len(closed)
        rows.append({"size": size, "alpha_two_partition_count": len(closed),
                     "closed_families_equal_direct_enumeration": True})
    return {"sizes": rows, "max_size": max_size,
            "alpha_two_partitions_checked": total,
            "count_formula_for_size_2k": "floor((k+1)/2)",
            "odd_sizes_have_no_alpha_two_strict_partitions": True,
            "finite_checks_are_not_general_proof": True,
            "target_file_read": False}


def unconditional_area_two_certificate(n: int) -> dict:
    """Forced area-two defects without C002, separated by the proved order ranges.

    Theorem 69.5 gives the unique zero defect for every n>=2.  For n>=5,
    Theorem 63.3 additionally forces the high terms at h=2,4; odd orders also
    force h=6.  Symmetry sends (N-h,2) to (2,N-h), hence h=2k gives defect k-1.
    """
    validate_order(n)
    N = n * n
    total_count = n * (n - 1) // 2
    forced_terms = [{
        "k": 1,
        "high_partition_size": 2,
        "low_exponent_after_symmetry": N - 2,
        "size_defect_on_double_corner": 0,
        "multiplicity": 1,
        "strict_partitions": [[2]],
        "sources": ["Theorem 69.5: unique area-two zero defect"],
    }]
    high_area_forcing = None
    if n >= 5:
        prefix = haa.forced_prefix(n)
        require(prefix["forced_through_depth"] == (7 if n % 2 else 5),
                (n, prefix["forced_through_depth"], "proved depth range"))
        require(not prefix["target_file_read"], (n, "unconditional source read a target"))
        high_terms = {(h, s): multiplicity
                      for h, s, multiplicity in prefix["forced_high_terms"]}
        forced_terms[0]["sources"].append("Theorem 63.3 at h=2")
        forced_k_values = [2] + ([3] if n % 2 else [])
        for k in forced_k_values:
            records = alpha_two_records(k)
            multiplicity = len(records)
            require(high_terms[(2 * k, 2)] == multiplicity,
                    (n, k, high_terms[(2 * k, 2)], multiplicity,
                     "unconditionally forced alpha-two term"))
            forced_terms.append({
                "k": k,
                "high_partition_size": 2 * k,
                "low_exponent_after_symmetry": N - 2 * k,
                "size_defect_on_double_corner": k - 1,
                "multiplicity": multiplicity,
                "strict_partitions": [row["partition"] for row in records],
                "sources": [f"Theorem 63.3 at h={2 * k}"],
            })
        high_area_forcing = {
            "source_theorem": "63.3",
            "model": "nonnegative real string model forced by area and Gaussian diagonal specializations",
            "forced_through_depth": prefix["forced_through_depth"],
            "alpha_two_terms_used": [[2 * row["k"], 2, row["multiplicity"]]
                                     for row in forced_terms],
            "pointwise_path_assignment_is_not_forced": True,
            "target_file_read": False,
        }
    forced_count = sum(row["multiplicity"] for row in forced_terms)
    residual_count = total_count - forced_count
    require(residual_count >= 0, (n, residual_count))
    remaining_lower_bound = 1 if n < 5 else (3 if n % 2 else 2)
    return {
        "n": n,
        "N": N,
        "assumptions": ["a correct area partner", "integer size-defect form |mu|-2d",
                        "q,t symmetry", "the forced target terms cited in sources"],
        "uses_C002": False,
        "uses_saved_target_coefficients": False,
        "zero_defect_multiplicity": 1,
        "zero_defect_uniqueness_source": "Theorem 69.5, for every n>=2",
        "negative_area_two_defects_excluded_by_degree_and_unique_max_area_endpoint": True,
        "global_nonnegativity_outside_the_near_full_fibers_claimed": False,
        "forced_terms": forced_terms,
        "forced_term_count": forced_count,
        "area_two_path_count": total_count,
        "remaining_term_count": residual_count,
        "remaining_size_defects_if_any_at_least": remaining_lower_bound,
        "high_area_forcing": high_area_forcing,
        "defect_zero_and_one_each_forced_once_for_n_at_least_5": n >= 5,
        "defect_two_multiplicity_two_for_odd_n_at_least_5": bool(n >= 5 and n % 2),
        "full_area_two_spectrum_for_general_n_claimed": False,
        "aggregate_forcing_does_not_assign_individual_double_corners": True,
    }


def conditional_area_two_certificate(n: int) -> dict:
    """C002/symmetry forcing on area two, including the residual boundary."""
    validate_order(n)
    N = n * n
    forced_terms = []
    for k in range(1, n):
        records = alpha_two_records(k)
        multiplicity = (k + 1) // 2
        require(len(records) == multiplicity, (n, k, "forced multiplicity"))
        forced_terms.append({
            "k": k,
            "high_partition_size": 2 * k,
            "high_area": N - 2 * k,
            "high_exponent_under_C002": 2,
            "low_area_after_symmetry": 2,
            "low_exponent_after_symmetry": N - 2 * k,
            "size_defect_on_double_corner": k - 1,
            "multiplicity": multiplicity,
            "strict_partitions": [row["partition"] for row in records],
        })
    forced_count = sum(row["multiplicity"] for row in forced_terms)
    total_count = n * (n - 1) // 2
    residual_count = total_count - forced_count
    require(forced_count == n * n // 4, (n, forced_count, "covered count"))
    require(residual_count == (n - 1) * (n - 1) // 4,
            (n, residual_count, "residual count"))
    require(forced_count + residual_count == total_count, n)
    unconditional_k_values = ([1] if n < 5 else [1, 2] + ([3] if n % 2 else []))
    for k in unconditional_k_values:
        row = forced_terms[k - 1]
        require(row["k"] == k and row["multiplicity"] == len(alpha_two_records(k)),
                (n, k, "conditional/unconditional initial segment"))
    return {
        "n": n,
        "N": N,
        "assumptions": ["C002 high-area alternating-sum formula for h<2n",
                        "q,t symmetry", "a correct area partner"],
        "forced_terms": forced_terms,
        "forced_exponent_range": [N - 2, N - 2 * (n - 1)],
        "forced_term_count": forced_count,
        "area_two_path_count": total_count,
        "residual_term_count": residual_count,
        "residual_exponents_at_most": N - 2 * n,
        "residual_size_defects_at_least": n - 1,
        "forced_defect_rule": "d=j with multiplicity 1+floor(j/2), 0<=j<=n-2",
        "zero_defect_multiplicity": forced_terms[0]["multiplicity"],
        "zero_defect_uniqueness_agrees_with_round63": forced_terms[0]["multiplicity"] == 1,
        "unconditionally_covered_initial_k_values": unconditional_k_values,
        "conditional_initial_segment_agrees_with_unconditional_theorems": True,
        "has_residual_not_determined_by_this_C002_argument": residual_count > 0,
        "full_area_two_spectrum_claimed": False,
        "aggregate_forcing_does_not_assign_individual_double_corners": True,
        "uses_saved_target_coefficients": False,
    }


def named_candidate_area_two_certificate(n: int, rule: str) -> dict:
    """Compare one old candidate with the conditional defect requirements."""
    validate_order(n)
    require(rule in RULES, rule)
    N = n * n
    distribution: collections.Counter = collections.Counter()
    exponent_distribution: collections.Counter = collections.Counter()
    delta = tuple(2 * n - 1 - 2 * row for row in range(n))
    for first in range(1, n + 1):
        for second in range(first + 1, n + 1):
            changed = list(delta)
            for row in (first, second):
                changed[row - 1] = 0 if row == n else changed[row - 1] - 1
            partition = tuple(part for part in changed if part)
            haa.validate_partition(partition, strict=True)
            require(len(partition) <= n and sum(partition) == N - 2
                    and all(part <= delta[index] for index, part in enumerate(partition)),
                    (n, rule, first, second, partition, "direct double-corner coordinates"))
            even_sum = sum(partition[1::2])
            threshold = 2 * n - 1
            if rule == "part_prefix":
                prefix = 0
                correction = 0
                for index, part in enumerate(partition, 1):
                    prefix += part
                    if index % 2 == 0:
                        correction += min(part, max(0, prefix - threshold))
            else:
                correction = max(0, partition[0] + even_sum - threshold)
            defect = even_sum - correction
            statistic = haa.alternating_sum(partition) + 2 * correction
            require(statistic == N - 2 - 2 * defect,
                    (n, rule, first, second, "double-corner defect identity"))
            expected_defect = 0 if first > 1 or n == 2 else 1
            require(defect == expected_defect,
                    (n, rule, first, second, defect, expected_defect,
                     "direct double-corner branch"))
            distribution[defect] += 1
            exponent_distribution[statistic] += 1
    expected = (collections.Counter({0: 1}) if n == 2 else
                collections.Counter({0: (n - 1) * (n - 2) // 2, 1: n - 1}))
    require(distribution == expected, (n, rule, distribution, expected))
    conditional = conditional_area_two_certificate(n)
    required_forced = {row["size_defect_on_double_corner"]: row["multiplicity"]
                       for row in conditional["forced_terms"]}
    forced_match = all(distribution[defect] == multiplicity
                       for defect, multiplicity in required_forced.items())
    residual_actual = sum(count for defect, count in distribution.items()
                          if defect >= n - 1)
    residual_match = residual_actual == conditional["residual_term_count"]
    # Keep the three checks explicit; do not hide a mismatch behind an aggregate total.
    matches = (forced_match and residual_match and
               sum(distribution.values()) == conditional["area_two_path_count"])
    require(matches == (n == 2), (n, rule, "conditional area-two match scope"))
    if n == 2:
        discrepancy = "none: the sole double corner has defect zero"
    elif n == 3:
        discrepancy = "defect one occurs twice instead of once; the required residual defect at least two is absent"
    else:
        discrepancy = "defect zero has binomial(n-1,2) copies instead of one; defect one also has n-1 copies instead of one"
    return {
        "n": n,
        "rule": rule,
        "double_corner_count": sum(distribution.values()),
        "actual_defect_distribution": {str(key): distribution[key]
                                       for key in sorted(distribution)},
        "actual_exponent_distribution": {str(key): exponent_distribution[key]
                                         for key in sorted(exponent_distribution, reverse=True)},
        "required_forced_defect_distribution": {str(key): required_forced[key]
                                                for key in sorted(required_forced)},
        "required_residual_count": conditional["residual_term_count"],
        "required_residual_defects_at_least": n - 1,
        "actual_residual_count": residual_actual,
        "forced_segment_matches": forced_match,
        "residual_count_matches": residual_match,
        "matches_all_these_conditional_area_two_constraints": matches,
        "first_conditional_discrepancy": discrepancy,
        "unconditional_global_exclusion_for_n_at_least_3_was_already_proved": True,
        "this_conditional_comparison_is_not_a_new_global_exclusion_claim": True,
        "uses_saved_target_coefficients": False,
    }


def target_audit(max_n: int = 9, target_path: str | Path = "data/polynomials.json") -> dict:
    """Finite saved-target comparison; never called by the main build or verifier."""
    require(type(max_n) is int and 2 <= max_n <= 9, max_n)
    targets = research.load_targets(target_path)
    orders = []
    for n in range(2, max_n + 1):
        N = n * n
        conditional = conditional_area_two_certificate(n)
        actual: collections.Counter = collections.Counter()
        for (area, exponent), multiplicity in targets[n].items():
            if area == 2:
                actual[exponent] += multiplicity
        forced: collections.Counter = collections.Counter()
        for row in conditional["forced_terms"]:
            forced[row["low_exponent_after_symmetry"]] += row["multiplicity"]
        residual = actual.copy()
        for exponent, multiplicity in forced.items():
            residual[exponent] -= multiplicity
        require(all(value >= 0 for value in residual.values()),
                (n, "saved target is below the conditionally forced segment"))
        residual = collections.Counter({key: value for key, value in residual.items()
                                        if value})
        require(sum(actual.values()) == n * (n - 1) // 2,
                (n, "saved area-two path count"))
        require(sum(residual.values()) == conditional["residual_term_count"],
                (n, residual, "saved residual count"))
        require(all(exponent <= N - 2 * n for exponent in residual),
                (n, residual, "saved residual upper bound"))
        orders.append({
            "n": n,
            "saved_target_status": ("saved direct output with D001 provenance limits"
                                    if n <= 6 else "conditional SL2-string completion"),
            "actual_area_two_exponents": [[key, actual[key]]
                                          for key in sorted(actual, reverse=True)],
            "conditionally_forced_exponents": [[key, forced[key]]
                                               for key in sorted(forced, reverse=True)],
            "residual_exponents_after_subtracting_forced": [[key, residual[key]]
                                                            for key in sorted(residual, reverse=True)],
            "residual_count_matches_closed_formula": True,
            "residual_exponents_satisfy_upper_bound": True,
        })
    return {
        "orders": orders,
        "target_file_read": True,
        "target_used_only_for_finite_audit": True,
        "not_called_by_build_analysis_or_verify_witness": True,
        "saved_target_provenance_not_independently_recomputed": True,
        "orders_7_through_9_remain_conditional": True,
        "conditional_theorem_does_not_depend_on_this_audit": True,
    }


def build_analysis(max_size: int = 60, max_n: int = 40) -> dict:
    """Build the deterministic Round-64 witness without reading a target."""
    require(type(max_size) is int and 40 <= max_size <= 80, max_size)
    require(type(max_n) is int and 5 <= max_n <= 60, max_n)
    regression = classification_regression(max_size)
    unconditional = [unconditional_area_two_certificate(n)
                     for n in range(2, max_n + 1)]
    conditional = [conditional_area_two_certificate(n)
                   for n in range(2, max_n + 1)]
    named = [named_candidate_area_two_certificate(n, rule)
             for n in range(2, 61) for rule in RULES]
    for base, extended in zip(unconditional, conditional):
        require(base["n"] == extended["n"], "unconditional/conditional order mismatch")
        extended_by_k = {row["k"]: row for row in extended["forced_terms"]}
        for row in base["forced_terms"]:
            other = extended_by_k[row["k"]]
            for key in ("high_partition_size", "low_exponent_after_symmetry",
                        "size_defect_on_double_corner", "multiplicity", "strict_partitions"):
                require(row[key] == other[key], (base["n"], row["k"], key,
                                                  "unconditional prefix is not conditional initial segment"))
        require(extended["unconditionally_covered_initial_k_values"]
                == [row["k"] for row in base["forced_terms"]],
                (base["n"], "unconditional initial k list"))
    sharpness = haa.verify_sharpness(8)
    require(sharpness["first_difference_depth"] == 6
            and [6, 2, 1, 2] in sharpness["first_difference_h_s_feasible_candidate"],
            "the even-order h=6 sharpness certificate changed")
    require(not sharpness["path_level_saturated_chain_realization_claimed"]
            and not sharpness["target_file_read"], "sharpness evidence boundary")
    require(all(row["zero_defect_multiplicity"] == 1 for row in conditional),
            "conditional spectrum must recover unique zero defect")
    require(all(row["forced_term_count"] == row["n"] ** 2 // 4
                for row in conditional), "forced-count formula")
    require(all(row["residual_term_count"] == (row["n"] - 1) ** 2 // 4
                for row in conditional), "residual-count formula")
    require(all(row["matches_all_these_conditional_area_two_constraints"] == (row["n"] == 2)
                for row in named), "named-candidate conditional comparison")
    return {
        "metadata": {
            "witness_kind": "area-two-conditional-spectrum-round64-v1",
            "round": 64,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/面积二上段频谱与双删角亏量.md",
            "alpha_two_classification_proved": True,
            "alpha_two_count_formula_proved": True,
            "unconditional_zero_defect_uniqueness_proved_for_n_at_least_2": True,
            "unconditional_defects_zero_and_one_proved_for_n_at_least_5": True,
            "unconditional_defect_two_multiplicity_two_proved_for_odd_n_at_least_5": True,
            "unconditional_prefix_uses_C002": False,
            "conditional_area_two_upper_spectrum_proved": True,
            "conditional_defect_multiplicities_proved": True,
            "conditional_theorems_assume_C002_and_qt_symmetry": True,
            "even_order_h6_forced_by_current_specializations": False,
            "even_order_h6_actual_target_refuted": False,
            "path_level_sharpness_realization_claimed": False,
            "full_area_two_spectrum_proved_from_C002": False,
            "residual_exponents_determined_for_general_n": False,
            "aggregate_terms_assigned_to_individual_double_corners": False,
            "named_candidates_repaired": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "classification_max_size": max_size,
            "conditional_orders": [2, max_n],
            "named_candidate_closed_orders": [2, 60],
            "even_order_sharpness_order": 8,
        },
        "general_formulas": {
            "pairing": "x_j=mu_(2j-1), y_j=mu_(2j) or 0; alpha=sum_j(x_j-y_j), each difference at least one",
            "alpha_two_families": "(2); (m+2,m), m>=1; (a+1,a,1), a>=2; (a+1,a,b+1,b), a>=b+2, b>=1",
            "size_and_count": "size=2k; count=floor((k+1)/2)",
            "unconditional_defects": "n>=2: d=0 once; n>=5: d=0,1 once each; odd n>=5: additionally d=2 twice",
            "unconditional_residual_lower_bounds": "n=2,3,4: other d>=1; even n>=5: other d>=2; odd n>=5: other d>=3",
            "conditional_area_two_upper_spectrum": "for 1<=k<n, exponent N-2k has multiplicity floor((k+1)/2)",
            "conditional_defects": "for 0<=j<=n-2, defect j has multiplicity 1+floor(j/2)",
            "conditional_residual": "floor((n-1)^2/4) paths remain; exponents<=N-2n, equivalently defects>=n-1",
            "count_identity": "floor(n^2/4)+floor((n-1)^2/4)=binomial(n,2)",
            "named_old_candidate_defects": "n=2: {0:1}; n>=3: {0:binomial(n-1,2), 1:n-1}",
        },
        "classification_regression": regression,
        "unconditional_area_two_certificates": unconditional,
        "conditional_area_two_certificates": conditional,
        "even_order_sharpness": sharpness,
        "named_candidate_area_two_certificates": named,
        "summary": {
            "classification_sizes_checked": [0, max_size],
            "alpha_two_partitions_checked": regression["alpha_two_partitions_checked"],
            "alpha_two_count_for_size_2k": "floor((k+1)/2)",
            "unconditional_orders_checked": [2, max_n],
            "unconditional_zero_defect_orders": "all n>=2",
            "unconditional_zero_and_one_defect_orders": "all n>=5",
            "unconditional_two_defect_multiplicity_two_orders": "odd n>=5",
            "conditional_orders_checked": [2, max_n],
            "conditional_forced_area_two_count": "floor(n^2/4)",
            "conditional_residual_count": "floor((n-1)^2/4)",
            "conditional_residual_defect_lower_bound": "n-1",
            "even_order_sharpness_first_difference": [6, 2, 1, 2],
            "even_order_sharpness_is_not_a_path_level_or_target_counterexample": True,
            "C002_alone_does_not_determine_residual_exponents_for_n_at_least_3": True,
            "named_candidates_match_conditional_area_two_constraints_only_at_n": 2,
            "target_audit_in_this_witness": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("classification_max_size"),
                             generation.get("conditional_orders", [None, None])[1])
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-size", type=int, default=60)
    parser.add_argument("--max-n", type=int, default=40)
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
    result = build_analysis(args.max_size, args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
