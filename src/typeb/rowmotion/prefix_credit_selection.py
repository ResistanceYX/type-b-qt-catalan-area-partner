#!/usr/bin/env python3
"""Round 63: prefix credit, zero-defect selection, and endpoint rigidity.

For a fitted strict partition put u=2n-1-mu_1, e_j=mu_(2j), and
o_j=mu_(2j+1), with missing o_j=0.  The part_prefix defect has the exact
residual-credit recursion R_1=u, R_(j+1)=[R_j-e_j-o_j]_+.  It is bounded by
min(r,u), proving c_simple<=c_part_prefix<=r in every order.  Exact equality
regimes and uniform divergence families are included.

Independently, every correct statistic s_d=|mu|-2d with arbitrary integer d
must have exactly one zero-defect single-corner deletion and exactly one
zero-defect double-corner deletion.  No upper or lower bound on d is needed:
area already fixes the partition size in each fiber.  Any rule saturating
whenever the first staircase row
is intact is therefore excluded for n>=3.  Selecting P_n or H_n as the longest
string fixes two different sparse selections.  Moreover, two longest-string
realizations of any correct partner must agree at depths 0,1,2 from either end;
in particular P_n and H_n cannot both be realized.  No rigidity beyond depth
two is claimed.

The deterministic build and verifier read no target coefficients and use no
solver.  Finite enumeration is a regression, never the source of the general
proofs.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.chains import principal_chains as pc
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import double_corner_coefficient as dcc
from typeb.rowmotion import explicit_chain_statistics as ecs
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import half_poset_extension as hpe
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
VerificationError = bco.VerificationError
require = bco.require
RULES = bco.RULES
FAMILIES = ("r_equals_u", "r_below_u", "r_above_u")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and type(minimum) is int and n >= minimum,
            (n, minimum))


def prefix_credit_certificate(n: int, partition: Partition) -> dict:
    """Replay the residual-credit proof for one fitted strict partition."""
    bco.validate_fitted_partition(n, partition)
    threshold = 2 * n - 1
    largest = partition[0] if partition else 0
    u = threshold - largest
    r = sum(partition[1::2])
    m = len(partition) // 2
    even_parts = [partition[2 * j - 1] for j in range(1, m + 1)]
    odd_after_even = [partition[2 * j] if 2 * j < len(partition) else 0
                      for j in range(1, m + 1)]

    residuals = [u]
    min_defects = []
    odd_losses = []
    direct_defects = []
    for j, (e, o) in enumerate(zip(even_parts, odd_after_even), 1):
        residual = residuals[-1]
        direct_even_correction = min(
            e, max(0, sum(partition[:2 * j]) - threshold)
        )
        direct_defect = e - direct_even_correction
        min_defect = min(e, residual)
        require(direct_defect == min_defect,
                (n, partition, j, "even-row residual identity"))
        odd_loss = max(0, residual - e) - max(0, residual - e - o)
        require(odd_loss >= 0, (n, partition, j, odd_loss))
        min_defects.append(min_defect)
        direct_defects.append(direct_defect)
        odd_losses.append(odd_loss)
        residuals.append(max(0, residual - e - o))

    defect = sum(min_defects)
    final_residual = residuals[-1]
    total_odd_loss = sum(odd_losses)
    require(defect == sum(direct_defects), (n, partition, "direct defect sum"))
    require(defect == u - final_residual - total_odd_loss,
            (n, partition, "credit balance", defect, residuals, odd_losses))
    require(0 <= defect <= min(r, u), (n, partition, defect, r, u))

    direct_prefix = 0
    prefix = 0
    for index, part in enumerate(partition, 1):
        prefix += part
        if index % 2 == 0:
            direct_prefix += min(part, max(0, prefix - threshold))
    c_pp = r - defect
    c_sim = max(0, r - u)
    require(c_pp == direct_prefix == bco.prefix_correction(n, partition),
            (n, partition, c_pp, direct_prefix))
    require(c_sim == bco.simple_correction(n, partition),
            (n, partition, c_sim))
    require(c_sim <= c_pp <= r, (n, partition, c_sim, c_pp, r))

    if r <= u:
        equality_condition = c_pp == 0
        equality_description = "r<=u: equality iff c_pp=0, equivalently every P_(2j)<=2n-1"
        if c_pp == 0:
            require(all(sum(partition[:2 * j]) <= threshold
                        for j in range(1, m + 1)), (n, partition, "zero prefix correction"))
        else:
            require(any(sum(partition[:2 * j]) > threshold
                        for j in range(1, m + 1)), (n, partition, "positive prefix correction"))
    else:
        equality_condition = final_residual == 0 and total_odd_loss == 0
        equality_description = "r>u: equality iff final residual and total odd-credit loss both vanish"
    require((c_pp == c_sim) == equality_condition,
            (n, partition, "exact equality regime"))
    difference = c_pp - c_sim
    if r >= u:
        require(difference == final_residual + total_odd_loss,
                (n, partition, "difference in r>=u regime"))

    alpha = haa.alternating_sum(partition)
    statistic_pp = alpha + 2 * c_pp
    statistic_sim = alpha + 2 * c_sim
    require(statistic_pp == bco.corrected_statistic(n, partition, "part_prefix"),
            (n, partition, "part_prefix statistic"))
    require(statistic_sim == bco.corrected_statistic(n, partition, "simple"),
            (n, partition, "simple statistic"))
    require(statistic_pp - statistic_sim == 2 * difference,
            (n, partition, "statistic difference"))
    return {
        "n": n,
        "partition": list(partition),
        "first_row_deficit_u": u,
        "even_position_sum_r": r,
        "even_parts": even_parts,
        "odd_after_even_parts_with_missing_zero": odd_after_even,
        "residual_credits": residuals,
        "even_row_defects": min_defects,
        "odd_credit_losses": odd_losses,
        "final_residual_credit": final_residual,
        "total_odd_credit_loss_W": total_odd_loss,
        "part_prefix_defect": defect,
        "simple_defect": min(r, u),
        "part_prefix_correction": c_pp,
        "simple_correction": c_sim,
        "correction_difference": difference,
        "part_prefix_statistic": statistic_pp,
        "simple_statistic": statistic_sim,
        "regime": "r<=u" if r <= u else "r>u",
        "equality_condition_holds": equality_condition,
        "candidates_equal": difference == 0,
        "equality_description": equality_description,
    }


def uniform_divergence_partition(n: int, family: str) -> Partition:
    """Three uniform strict-divergence families covering all r,u regimes."""
    require(family in FAMILIES, (family, "unknown divergence family"))
    if family in ("r_equals_u", "r_below_u"):
        validate_order(n, 5)
        partition = ((2 * n - 5, 3, 2, 1) if family == "r_equals_u"
                     else (2 * n - 6, 3, 2, 1))
    else:
        validate_order(n, 6)
        partition = (2 * n - 6, 4, 3, 2, 1)
    bco.validate_fitted_partition(n, partition)
    return partition


def uniform_divergence_certificate(n: int, family: str) -> dict:
    """Closed arithmetic for one uniform family; no enumeration is used."""
    partition = uniform_divergence_partition(n, family)
    row = prefix_credit_certificate(n, partition)
    expected = {
        "r_equals_u": {"u": 4, "r": 4, "defect": 3, "W": 1,
                       "c_pp": 1, "c_sim": 0, "residuals": [4, 0, 0],
                       "s_pp": 2 * n - 5, "s_sim": 2 * n - 7},
        "r_below_u": {"u": 5, "r": 4, "defect": 3, "W": 2,
                      "c_pp": 1, "c_sim": 0, "residuals": [5, 0, 0],
                      "s_pp": 2 * n - 6, "s_sim": 2 * n - 8},
        "r_above_u": {"u": 5, "r": 6, "defect": 4, "W": 1,
                      "c_pp": 2, "c_sim": 1, "residuals": [5, 0, 0],
                      "s_pp": 2 * n - 4, "s_sim": 2 * n - 6},
    }[family]
    actual = {
        "u": row["first_row_deficit_u"],
        "r": row["even_position_sum_r"],
        "defect": row["part_prefix_defect"],
        "W": row["total_odd_credit_loss_W"],
        "c_pp": row["part_prefix_correction"],
        "c_sim": row["simple_correction"],
        "residuals": row["residual_credits"],
        "s_pp": row["part_prefix_statistic"],
        "s_sim": row["simple_statistic"],
    }
    require(actual == expected, (n, family, actual, expected))
    require(row["correction_difference"] == 1 and not row["candidates_equal"],
            (n, family, "strict divergence"))
    return {
        "n": n,
        "family": family,
        "partition": list(partition),
        **actual,
        "correction_difference": 1,
        "statistic_difference": 2,
        "uniform_arbitrary_order_witness": True,
    }


def credit_regression(max_n: int = 9) -> dict:
    """Exhaust finite orders; the general comparison is proved independently."""
    validate_order(max_n, 4)
    require(max_n <= 9, max_n)
    orders = []
    for n in range(1, max_n + 1):
        differences: collections.Counter = collections.Counter()
        regimes: collections.Counter = collections.Counter()
        digest = hashlib.sha256()
        partitions = gsp.fitted_strict_partitions(n)
        for partition in partitions:
            row = prefix_credit_certificate(n, partition)
            difference = row["correction_difference"]
            differences[difference] += 1
            regimes[(row["regime"], difference > 0)] += 1
            digest.update(json.dumps(
                [list(partition), row["part_prefix_correction"],
                 row["simple_correction"], row["part_prefix_defect"],
                 row["residual_credits"], row["odd_credit_losses"]],
                separators=(",", ":")
            ).encode())
        if n <= 4:
            require(set(differences) == {0}, (n, "no divergence below order five"))
        else:
            require(any(value > 0 for value in differences), (n, "divergence exists"))
        if n == 5:
            require(differences == collections.Counter({0: 250, 1: 2}),
                    (n, "complete order-five divergence classification", differences))
        orders.append({
            "n": n,
            "fitted_partitions_checked": len(partitions),
            "correction_difference_distribution": {
                str(key): differences[key] for key in sorted(differences)
            },
            "strict_divergence_count": sum(value for key, value in differences.items()
                                           if key > 0),
            "strict_r_at_most_u_count": sum(value for (regime, strict), value in regimes.items()
                                            if regime == "r<=u" and strict),
            "strict_r_above_u_count": sum(value for (regime, strict), value in regimes.items()
                                          if regime == "r>u" and strict),
            "maximum_difference_finite_observation_only": max(differences),
            "row_digest_sha256": digest.hexdigest(),
            "all_recurrence_balance_bound_and_equality_checks_passed": True,
        })
    return {
        "orders": orders,
        "first_order_with_strict_divergence": 5,
        "orders_below_five_have_no_divergence": True,
        "order_five_has_exactly_two_divergent_partitions": True,
        "maximum_difference_sequence_is_not_a_general_formula": True,
        "target_file_read": False,
        "finite_checks_are_not_general_proof": True,
    }


def candidate_zero_defect_certificate(n: int, rule: str) -> dict:
    """Evaluate the general near-full selection theorem on one named rule."""
    validate_order(n, 2)
    require(rule in RULES, rule)
    N = n * n
    delta = gsp.staircase(n)
    delta_r = haa.odd_even_sums(delta)[1]
    delta_defect = delta_r - bco.correction(n, delta, rule)
    require(delta_defect == 0 and bco.corrected_statistic(n, delta, rule) == N,
            (n, rule, "full endpoint"))

    single_rows = []
    single_zero_rows = []
    for deleted_row, partition, _ in bco.near_full_partitions(n):
        r = haa.odd_even_sums(partition)[1]
        defect = r - bco.correction(n, partition, rule)
        statistic = bco.corrected_statistic(n, partition, rule)
        require(statistic == N - 1 - 2 * defect,
                (n, rule, deleted_row, "single-corner defect"))
        if defect == 0:
            single_zero_rows.append(deleted_row)
        single_rows.append({"deleted_row": deleted_row, "defect": defect})
    require(single_zero_rows == list(range(2, n + 1)),
            (n, rule, "named rules saturate exactly noninitial single corners"))

    double_zero_pairs = []
    for first, second, partition, _ in dcc.double_corner_partitions(n):
        r = haa.odd_even_sums(partition)[1]
        defect = r - bco.correction(n, partition, rule)
        statistic = bco.corrected_statistic(n, partition, rule)
        require(statistic == N - 2 - 2 * defect,
                (n, rule, first, second, "double-corner defect"))
        if defect == 0:
            double_zero_pairs.append([first, second])
    expected_pairs = ([[1, 2]] if n == 2 else
                      [[first, second] for first in range(2, n + 1)
                       for second in range(first + 1, n + 1)])
    require(double_zero_pairs == expected_pairs,
            (n, rule, "named-rule double-corner zero set"))

    longest = bco.longest_string_certificate(n)
    require(longest["forced_low_area_terms_after_symmetry"][:3]
            == [[0, N, 1], [1, N - 1, 1], [2, N - 2, 1]],
            (n, rule, "two endpoint coefficients"))
    first_count = len(single_zero_rows)
    second_count = len(double_zero_pairs)
    require(first_count == n - 1, (n, rule, first_count))
    require(second_count == dcc.expected_second_coefficient(n),
            (n, rule, second_count))
    return {
        "n": n,
        "rule": rule,
        "full_staircase_defect": delta_defect,
        "single_corner_count": n,
        "single_zero_defect_rows": single_zero_rows,
        "single_zero_defect_count": first_count,
        "double_corner_count": n * (n - 1) // 2,
        "double_zero_defect_pairs": double_zero_pairs,
        "double_zero_defect_count": second_count,
        "correct_size_defect_partner_would_require_single_count": 1,
        "correct_size_defect_partner_would_require_double_count": 1,
        "first_layer_excludes_this_rule": first_count != 1,
        "second_layer_excludes_this_rule": second_count != 1,
        "untouched_first_row_saturation_class_excluded_for_n_at_least_3": True,
        "second_layer_class_exclusion_for_n_at_least_4": True,
        "proof_uses_C002": False,
        "proof_uses_saved_target_coefficients": False,
    }


def zero_defect_regression(max_n: int = 9) -> dict:
    """Independently aggregate all partitions and compare with corner zero sets."""
    validate_order(max_n, 2)
    require(max_n <= 9, max_n)
    orders = []
    for n in range(2, max_n + 1):
        N = n * n
        partitions = gsp.fitted_strict_partitions(n)
        row = {"n": n, "fitted_partitions_checked": len(partitions)}
        for rule in RULES:
            certificate = candidate_zero_defect_certificate(n, rule)
            first_contributors = 0
            second_contributors = 0
            for partition in partitions:
                size = sum(partition)
                statistic = bco.corrected_statistic(n, partition, rule)
                if N - size == 1 and statistic == N - 1:
                    first_contributors += 1
                if N - size == 2 and statistic == N - 2:
                    second_contributors += 1
                if partition and partition[0] == 2 * n - 1:
                    r = haa.odd_even_sums(partition)[1]
                    require(bco.correction(n, partition, rule) == r,
                            (n, rule, partition, "untouched first row must saturate"))
            require(first_contributors == certificate["single_zero_defect_count"],
                    (n, rule, "all possible first-layer contributors"))
            require(second_contributors == certificate["double_zero_defect_count"],
                    (n, rule, "all possible second-layer contributors"))
            row[rule] = {
                "all_partition_first_layer_contributors": first_contributors,
                "all_partition_second_layer_contributors": second_contributors,
                "required_partner_coefficient_at_each_position": 1,
                "untouched_first_row_saturation_checked_on_every_partition": True,
            }
        orders.append(row)
    return {
        "orders": orders,
        "target_file_read": False,
        "general_theorem_applies_to_arbitrary_integer_d_not_only_these_two_rules": True,
        "bounds_on_d_are_not_needed_in_the_near_full_fibers": True,
        "finite_checks_are_not_general_proof": True,
    }


def endpoint_rigidity_certificate(n: int) -> dict:
    """Depth 0,1,2 rigidity for any correct partner's longest-string chains."""
    validate_order(n, 2)
    N = n * n
    longest = bco.longest_string_certificate(n)
    low = longest["forced_low_area_terms_after_symmetry"][:3]
    high = longest["forced_high_area_terms"][:3]
    require(low == [[0, N, 1], [1, N - 1, 1], [2, N - 2, 1]],
            (n, "low endpoint coefficients"))
    require(high == [[N, 0, 1], [N - 1, 1, 1], [N - 2, 2, 1]],
            (n, "high endpoint terms"))
    return {
        "n": n,
        "forced_low_area_area_exponent_coefficient": low,
        "forced_high_area_area_exponent_coefficient": high,
        "all_longest_string_chain_realizations_share_low_vertices_through_area": 2,
        "all_longest_string_chain_realizations_share_high_vertices_from_area": "N-2 through N",
        "low_rigidity_reason": "two different vertices would give coefficient at least two, but forced coefficient is one",
        "high_rigidity_reason": "the path fibers of sizes zero, one, and two are singletons",
        "rigidity_beyond_depth_two_proved": False,
        "applies_to_arbitrary_correct_partner_not_only_size_defect_rules": True,
        "uses_C002": False,
        "uses_saved_target_coefficients": False,
    }


def chain_corner_selection(n: int, chain_name: str) -> dict:
    """The zero-defect selection forced by choosing P_n or H_n."""
    validate_order(n, 3)
    require(chain_name in ("P_n", "H_n"), chain_name)
    chain = pc.principal_chain(n) if chain_name == "P_n" else hpe.half_poset_chain(n)
    ecs.validate_longest_chain(n, chain, chain_name)
    actual_first = gsp.root_filter_partition(n, chain[1])
    actual_second = gsp.root_filter_partition(n, chain[2])
    if chain_name == "P_n":
        expected_first = bco.near_full_partitions(n)[n - 1][1]
        expected_second = next(row[2] for row in dcc.double_corner_partitions(n)
                               if row[:2] == (n - 1, n))
        selected_single = [n]
        selected_double = [[n - 1, n]]
    else:
        expected_first = ecs.prefix_partition(n, 1)
        expected_second = ecs.prefix_partition(n, 2)
        selected_single = [n - 1]
        selected_double = [[n - 2, n - 1]]
    require(actual_first == expected_first, (n, chain_name, "area-one corner"))
    require(actual_second == expected_second, (n, chain_name, "area-two corner"))
    return {
        "n": n,
        "chain": chain_name,
        "area_one_word": chain[1],
        "area_two_word": chain[2],
        "area_one_partition": list(actual_first),
        "area_two_partition": list(actual_second),
        "conditional_zero_defect_single_rows": selected_single,
        "conditional_zero_defect_double_pairs": selected_double,
        "condition": "a correct s=|mu|-2d with integer d and this chain realizing the longest string",
        "all_other_single_and_double_corners_must_have_positive_defect_under_this_selection": True,
        "existence_of_such_a_global_rule_not_proved": True,
    }


def chain_rigidity_certificate(n: int) -> dict:
    """Combine endpoint rigidity with the two explicit chain selections."""
    validate_order(n, 3)
    endpoint = endpoint_rigidity_certificate(n)
    principal = chain_corner_selection(n, "P_n")
    half = chain_corner_selection(n, "H_n")
    require(principal["area_one_word"] != half["area_one_word"],
            (n, "P and H must differ at area one"))
    require(principal["area_one_partition"] != half["area_one_partition"],
            (n, "distinct area-one partitions"))
    require(principal["conditional_zero_defect_single_rows"]
            != half["conditional_zero_defect_single_rows"], n)
    return {
        "n": n,
        "endpoint_rigidity": endpoint,
        "P_n_selection": principal,
        "H_n_selection": half,
        "P_and_H_have_distinct_area_one_vertices": True,
        "if_both_realized_longest_string_their_area_one_contribution_would_be": 2,
        "forced_target_coefficient_at_that_position": 1,
        "one_correct_partner_cannot_realize_both_P_and_H_as_longest_strings": True,
        "this_does_not_deny_that_both_are_geometric_longest_chains": True,
        "this_does_not_select_either_chain_for_an_unknown_partner": True,
        "rigidity_beyond_depth_two_claimed": False,
    }


def build_analysis(max_n: int = 9) -> dict:
    """Build the deterministic, target-free Round-63 witness."""
    validate_order(max_n, 5)
    require(max_n <= 9, max_n)
    regression = credit_regression(max_n)
    zero_regression = zero_defect_regression(max_n)
    boundary_specs = [
        (1, ()), (1, (1,)), (4, ()), (4, (7,)),
        (4, (5, 2, 1)), (4, (6, 3, 2, 1)), (5, gsp.staircase(5)),
    ]
    boundaries = [prefix_credit_certificate(n, partition)
                  for n, partition in boundary_specs]
    divergence = ([uniform_divergence_certificate(n, family)
                   for n in range(5, 31) for family in FAMILIES[:2]]
                  + [uniform_divergence_certificate(n, "r_above_u")
                     for n in range(6, 31)])
    zero_certificates = [candidate_zero_defect_certificate(n, rule)
                         for n in range(2, 31) for rule in RULES]
    rigidity = [chain_rigidity_certificate(n) for n in range(3, 31)]
    require(all(row["one_correct_partner_cannot_realize_both_P_and_H_as_longest_strings"]
                for row in rigidity), "P/H incompatibility")
    require(all(not row["endpoint_rigidity"]["rigidity_beyond_depth_two_proved"]
                for row in rigidity), "do not extend depth-two rigidity")
    return {
        "metadata": {
            "witness_kind": "prefix-credit-zero-defect-selection-round63-v1",
            "round": 63,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/前缀信用与零亏量选择.md",
            "prefix_credit_recursion_proved": True,
            "candidate_comparison_for_every_order_proved": True,
            "exact_equality_regimes_proved": True,
            "strict_divergence_from_order_five_onward_proved": True,
            "near_full_zero_defect_selection_for_every_correct_size_defect_rule_proved": True,
            "untouched_first_row_saturation_subclass_excluded": True,
            "all_nonlocal_statistics_excluded": False,
            "depth_two_two_sided_chain_rigidity_proved": True,
            "P_and_H_cannot_both_be_longest_string_realizations_for_one_correct_partner": True,
            "rigidity_beyond_depth_two_proved": False,
            "uses_C002": False,
            "uses_Gaussian_second_exponent_marginal": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "max_n": max_n,
            "credit_exhaustive_orders": [1, max_n],
            "zero_defect_exhaustive_orders": [2, max_n],
            "closed_arithmetic_orders": [2, 30],
            "chain_coordinate_orders": [3, 30],
        },
        "general_formulas": {
            "u_and_defects": "u=2n-1-mu_1; d_sim=min(r,u); d_pp=r-c_pp",
            "residual_credit": "R_1=u; R_(j+1)=[R_j-e_j-o_j]_+, e_j=mu_(2j), o_j=mu_(2j+1), missing o_j=0",
            "part_prefix_defect": "d_pp=sum_j min(e_j,R_j)",
            "credit_balance": "d_pp=u-R_(m+1)-W, W=sum_j([R_j-e_j]_+-[R_j-e_j-o_j]_+)",
            "comparison": "0<=d_pp<=min(r,u), equivalently c_sim<=c_pp<=r",
            "equality_r_at_most_u": "if r<=u, equality iff c_pp=0, equivalently P_(2j)<=2n-1 for every j",
            "equality_r_above_u": "if r>u, equality iff R_(m+1)=W=0",
            "difference_r_at_least_u": "if r>=u, c_pp-c_sim=R_(m+1)+W",
            "first_divergence": "no divergence for n<=4; (2n-5,3,2,1) diverges for every n>=5",
            "correct_size_defect_rule": "for arbitrary integer d, d(delta_n)=0; exactly one zero-defect among n single corners and among binomial(n,2) double corners",
            "untouched_first_row_saturation_exclusion": "if mu_1=2n-1 forces d=0, the rule fails for n>=3 by single corners and independently for n>=4 by double corners",
            "P_n_conditional_selection": "if P_n realizes the longest string, zero singles={n}, zero doubles={(n-1,n)}",
            "H_n_conditional_selection": "if H_n realizes the longest string, zero singles={n-1}, zero doubles={(n-2,n-1)}",
            "two_sided_rigidity": "all longest-string realizations of a correct partner coincide at areas 0,1,2 and N-2,N-1,N",
            "P_H_incompatibility": "no correct partner can realize both P_n and H_n as longest strings for n>=3",
        },
        "boundary_credit_certificates": boundaries,
        "uniform_divergence_families": divergence,
        "credit_regression": regression,
        "candidate_zero_defect_certificates": zero_certificates,
        "zero_defect_regression": zero_regression,
        "chain_rigidity_certificates": rigidity,
        "summary": {
            "orders_exhaustively_checked_for_credit": [1, max_n],
            "fitted_partitions_checked_for_credit": sum(
                row["fitted_partitions_checked"] for row in regression["orders"]
            ),
            "first_strict_divergence_order": 5,
            "order_five_strict_divergence_count": 2,
            "uniform_divergence_families_proved": list(FAMILIES),
            "candidate_inequality": "c_sim<=c_pp<=r for every fitted partition",
            "near_full_required_zero_defect_counts": [1, 1],
            "named_candidate_single_zero_count": "n-1",
            "named_candidate_double_zero_count": "1 at n=2; binomial(n-1,2) for n>=3",
            "untouched_first_row_saturation_rules_obstructed_from_n": 3,
            "second_layer_obstruction_from_n": 4,
            "longest_string_rigidity_depth_at_each_end": 2,
            "rigidity_beyond_depth_two_claimed": False,
            "P_H_simultaneous_realization_possible_for_correct_partner": False,
            "target_audit_in_this_witness": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis(raw.get("generation", {}).get("max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=9)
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
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
