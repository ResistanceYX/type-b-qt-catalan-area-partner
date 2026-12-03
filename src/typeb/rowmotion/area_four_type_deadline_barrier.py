#!/usr/bin/env python3
"""Round 115: type-stratified deadlines and the J-simple obstruction.

A full assignment is J-simple when every layer k>=2 contains exactly one j=1
base and hence k-2 pair bases.  Type-oldest-first selects J_b at layer b and
uses oldest-first on the remaining pair slots.  It is full and pointwise
optimal among J-simple assignments.  If B(x) is the least K with
C(K-1,2)>=C(x,3), every J-simple assignment has cohort completion at least

    U(x) = max(x+1, B(x)),

and type-oldest-first attains U(x).  Relative to the unrestricted deadline
L(x), one always has U(x)=L(x) or L(x)+1.  Equality is determined by the
triangular slack.  The first strict case is x=8: L(8)=12 but U(8)=13, since
55 pair slots are available by layer 12 while C(8,3)=56 pair bases are
eligible.  Thus no J-simple full assignment is cohort-deadline optimal.

The same quadratic/cubic comparison gives B(x)^2/x^3 -> 1/3.  Consequently
pair bases in a J-simple full assignment cannot have uniformly bounded
additive delay or a uniform linear layer bound, although type-oldest-first
assigns every J_b with delay exactly one.  All target exponents remain
conditional; no actual target statistic is identified.  The main build reads
no saved targets and uses no solver.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

from typeb.rowmotion import area_four_cohort_deadline as acd
from typeb.rowmotion import area_four_full_assignment_backlog as afb

Base = afb.Base
Partition = afb.Partition
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四类型分层截止障碍.json"
MAX_COHORT = 50
DIRECT_MAX_ORDER = 12
STABLE_MAX_ORDER = 24


class VerificationError(ValueError):
    """A type quota, deadline, coverage, target, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_cohort(x: int) -> None:
    require(type(x) is int and x >= 1, x)


def pair_eligible_count(x: int) -> int:
    validate_cohort(x)
    return math.comb(x, 3)


def pair_cumulative_quota(layers: int) -> int:
    """Pair positions through the given layer in any J-simple assignment."""
    require(type(layers) is int and layers >= 1, layers)
    return math.comb(layers - 1, 2)


def pair_backlog_count(layer: int) -> int:
    require(type(layer) is int and layer >= 1, layer)
    value = pair_eligible_count(layer) - pair_cumulative_quota(layer)
    require(value == math.comb(layer - 1, 3) and value >= 0, (layer, value))
    return value


def pair_deadline(x: int) -> int:
    """Least K with C(K-1,2)>=C(x,3), the J-simple pair-capacity deadline."""
    need = pair_eligible_count(x)
    lo, hi = 1, 1
    while pair_cumulative_quota(hi) < need:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if pair_cumulative_quota(mid) >= need:
            hi = mid
        else:
            lo = mid + 1
    require(pair_cumulative_quota(lo) >= need and
            (lo == 1 or pair_cumulative_quota(lo - 1) < need), (x, need, lo))
    return lo


def j_simple_deadline(x: int) -> int:
    """Pointwise optimal cohort completion within all J-simple assignments."""
    return max(x + 1, pair_deadline(x))


def deadline_slack(x: int) -> int:
    L = acd.deadline_layer(x)
    value = afb.cumulative_quota(L) - acd.eligible_count(x)
    require(value >= 0, (x, L, value))
    return value


def type_margin(x: int) -> int:
    value = acd.deadline_layer(x) - x - 1
    require(value >= 0, (x, value))
    return value


def deadline_gap(x: int) -> int:
    L, U = acd.deadline_layer(x), j_simple_deadline(x)
    gap = U - L
    require(gap in (0, 1), (x, L, U, gap))
    require((gap == 0) == (deadline_slack(x) >= type_margin(x)),
            (x, L, U, deadline_slack(x), type_margin(x)))
    return gap


def j_simple_oldest_assignment(max_layer: int) -> list[list[Base]]:
    """Select J_b at layer b and oldest eligible pairs in all remaining slots."""
    require(type(max_layer) is int and 3 <= max_layer <= 250, max_layer)
    pairs: list[Base] = []
    assignment: list[list[Base]] = []
    for k in range(1, max_layer + 1):
        if k == 1:
            assignment.append([])
            continue
        if k >= 3:
            pairs.extend(afb.pair(k, i, j) for i in range(2, k)
                         for j in range(i + 1, k + 1))
        selected_pairs = pairs[:k - 2]
        pairs = pairs[k - 2:]
        row = [afb.j1(k)] + selected_pairs
        require(len(row) == k - 1 and
                sum(base[0] == "j1" for base in row) == 1 and
                len(selected_pairs) == k - 2, (k, row))
        require(all(afb.minimum_layer(base) <= k for base in row), (k, row))
        require(len(pairs) == pair_backlog_count(k), (k, len(pairs)))
        assignment.append(row)
    return assignment


def j_simple_locations(assignment: list[list[Base]]) -> dict[Base, int]:
    require(len(assignment) >= 3, len(assignment))
    require(assignment[0] == [], assignment[0])
    for k, row in enumerate(assignment[1:], 2):
        require(len(row) == k - 1, (k, len(row)))
        require(sum(base[0] == "j1" for base in row) == 1, (k, row))
        require(sum(base[0] == "pair" for base in row) == k - 2, (k, row))
    return acd.assignment_locations(assignment)


def completion_layers(locations: dict[Base, int], x: int) -> dict[str, int]:
    validate_cohort(x)
    eligible = afb.eligible_bases(x)
    require(all(base in locations for base in eligible), (x, "missing bases"))
    j_bases = [afb.j1(order) for order in range(2, x + 2)]
    pair_bases = [base for base in eligible if base[0] == "pair"]
    j_completion = max(locations[base] for base in j_bases)
    pair_completion = max((locations[base] for base in pair_bases), default=0)
    overall = max(locations[base] for base in eligible)
    require(overall == max(j_completion, pair_completion), (x, overall))
    return {"j_completion": j_completion, "pair_completion": pair_completion,
            "overall_completion": overall}


def cohort_certificate(assignment: list[list[Base]]) -> tuple[list[dict], dict]:
    locations = j_simple_locations(assignment)
    for order in range(2, MAX_COHORT + 2):
        require(locations[afb.j1(order)] == order, order)
    rows = []
    for x in range(1, MAX_COHORT + 1):
        L, B, U = (acd.deadline_layer(x), pair_deadline(x), j_simple_deadline(x))
        E, pair_E = acd.eligible_count(x), pair_eligible_count(x)
        H, D = deadline_slack(x), type_margin(x)
        completion = completion_layers(locations, x)
        expected_pair_completion = B if pair_E else 0
        require(completion == {"j_completion": x + 1,
                               "pair_completion": expected_pair_completion,
                               "overall_completion": U}, (x, completion, B, U))
        gap = deadline_gap(x)
        row = {
            "cohort_x": x,
            "eligible_count_E_x": E,
            "eligible_pair_count_C_x_3": pair_E,
            "unrestricted_deadline_L_x": L,
            "quota_before_unrestricted_deadline_Q_L_minus_1": afb.cumulative_quota(L - 1),
            "pair_capacity_through_unrestricted_deadline": pair_cumulative_quota(L),
            "unrestricted_deadline_slack_H_x": H,
            "j_simple_type_margin_D_x": D,
            "pair_deadline_B_x": B,
            "j_simple_lower_bound_U_x": U,
            "type_oldest_j_completion": completion["j_completion"],
            "type_oldest_pair_completion": completion["pair_completion"],
            "type_oldest_overall_completion": completion["overall_completion"],
            "gap_U_minus_L": gap,
            "equality_iff_slack_at_least_type_margin": H >= D,
            "cohort_deadline_optimal_j_simple_assignment_possible": gap == 0,
        }
        require(row["equality_iff_slack_at_least_type_margin"] == (gap == 0), row)
        rows.append(row)
    failures = [row["cohort_x"] for row in rows if row["gap_U_minus_L"] == 1]
    require(failures[0] == 8, failures[:3])
    require(all(row["gap_U_minus_L"] == 0 for row in rows[:7]), rows[:8])
    first = rows[7]
    require((first["unrestricted_deadline_L_x"], first["j_simple_lower_bound_U_x"],
             first["pair_capacity_through_unrestricted_deadline"],
             first["eligible_pair_count_C_x_3"], first["unrestricted_deadline_slack_H_x"],
             first["j_simple_type_margin_D_x"]) == (12, 13, 55, 56, 2, 3), first)
    eligible = set(afb.eligible_bases(MAX_COHORT))
    require(eligible <= set(locations), "finite full-coverage check failed")
    summary = {
        "cohorts_checked": MAX_COHORT,
        "eligible_bases_in_largest_checked_union": len(eligible),
        "selected_bases_in_finite_assignment": len(locations),
        "maximum_unrestricted_deadline": acd.deadline_layer(MAX_COHORT),
        "maximum_j_simple_deadline": j_simple_deadline(MAX_COHORT),
        "first_cohort_with_strict_j_simple_penalty": failures[0],
        "cohorts_with_one_layer_penalty": len(failures),
        "penalty_cohorts": failures,
        "j_simple_pointwise_optimal_assignment_constructed": True,
        "j_simple_and_cohort_deadline_optimal_compatible": False,
        "finite_checks_reinforce_but_do_not_replace_arbitrary_order_proof": True,
    }
    return rows, summary


def layer_sample(assignment: list[list[Base]], through: int = 8) -> list[dict]:
    return [{"k": k, "j1_count": sum(base[0] == "j1" for base in assignment[k - 1]),
             "pair_count": sum(base[0] == "pair" for base in assignment[k - 1]),
             "bases": [afb.base_record(base) for base in assignment[k - 1]]}
            for k in range(1, through + 1)]


def stable_census(assignment: list[list[Base]]) -> list[dict]:
    census = []
    for n in range(3, STABLE_MAX_ORDER + 1):
        targets = [afb.base_target(n, base) for k in range(1, n - 1)
                   for base in assignment[k - 1]]
        expected = math.comb(n - 2, 2)
        require(len(targets) == expected and len(set(targets)) == expected,
                (n, len(targets), len(set(targets))))
        direct = n <= DIRECT_MAX_ORDER
        if direct:
            require(set(targets) <= afb.direct_deep_targets(n),
                    (n, "outside direct deep class"))
        census.append({"n": n, "stable_layers": n - 2,
                       "selected_target_total": expected,
                       "all_targets_distinct": True,
                       "direct_deep_membership_checked": direct})
    return census


def target_certificate(assignment: list[list[Base]]) -> dict:
    rows = []
    expected = {
        (4, 2): [[6, 5, 1]],
        (5, 3): [[8, 7, 3, 2, 1], [8, 7, 4, 2]],
        (6, 4): [[10, 9, 5, 4, 3, 1], [10, 9, 6, 4, 2, 1],
                 [10, 9, 6, 4, 3]],
    }
    for (n, k), expected_targets in expected.items():
        targets = [afb.base_target(n, base) for base in assignment[k - 1]]
        require([list(target) for target in targets] == expected_targets,
                (n, k, targets))
        require(set(targets) <= afb.direct_deep_targets(n), (n, k))
        rows.append({"n": n, "k": k,
                     "bases": [afb.base_record(base) for base in assignment[k - 1]],
                     "targets": [list(target) for target in targets],
                     "conditional_second_exponent": afb.layer_exponent(n, k),
                     "conditional_size_defect": afb.layer_defect(n, k),
                     "direct_deep_membership_checked": True,
                     "actual_target_choice_proved": False})
    oldest = afb.oldest_first_assignment(6)
    within = acd.within_cohort_swap_assignment(oldest)
    require(assignment[1] == within[1] == oldest[1], "order-four layer mismatch")
    require(assignment[2] == within[2] and assignment[2] != oldest[2],
            "order-five type comparison")
    require(assignment[3] != within[3] and assignment[3] != oldest[3],
            "order-six type comparison")
    j_counts = {
        "round114_oldest_first": [sum(base[0] == "j1" for base in row)
                                  for row in oldest[1:6]],
        "round114_within_cohort_swap": [sum(base[0] == "j1" for base in row)
                                        for row in within[1:6]],
        "round115_type_oldest": [sum(base[0] == "j1" for base in row)
                                 for row in assignment[1:6]],
    }
    require(j_counts["round115_type_oldest"] == [1, 1, 1, 1, 1], j_counts)
    require(any(count != 1 for count in j_counts["round114_oldest_first"]), j_counts)
    require(any(count != 1 for count in j_counts["round114_within_cohort_swap"]), j_counts)
    return {
        "early_type_oldest_targets": rows,
        "order_5_layer_3_matches_round114_within_cohort_swap": True,
        "order_6_layer_4_differs_from_both_round114_assignments": True,
        "j1_counts_in_layers_2_through_6": j_counts,
        "round114_oldest_first_is_j_simple": False,
        "round114_within_cohort_swap_is_j_simple": False,
        "round115_type_oldest_is_j_simple": True,
        "early_type_choice_extends_to_deadline_optimal_j_simple_assignment": False,
        "actual_target_choice_proved": False,
    }


def growth_certificate() -> dict:
    samples = []
    for x in (1, 2, 3, 4, 5, 6, 7, 8, 10, 20, 30, 40, 50):
        L, B, U = acd.deadline_layer(x), pair_deadline(x), j_simple_deadline(x)
        b_ratio, u_ratio = Fraction(B * B, x ** 3), Fraction(U * U, x ** 3)
        samples.append({"x": x, "L_x": L, "B_x": B, "U_x": U,
                        "B_squared_over_x_cubed": str(b_ratio),
                        "U_squared_over_x_cubed": str(u_ratio),
                        "B_squared_over_x_cubed_float_for_display_only": float(b_ratio),
                        "U_squared_over_x_cubed_float_for_display_only": float(u_ratio)})
    examples = []
    for kind, constants in (("additive", (1, 2, 4)),
                            ("multiplicative", (1, 2))):
        for C in constants:
            for x in range(1, MAX_COHORT + 1):
                B = pair_deadline(x)
                rhs = x + C if kind == "additive" else C * x
                if B > rhs:
                    examples.append({"bound_kind": kind, "constant_C": C,
                                     "first_x_in_certified_range": x, "B_x": B,
                                     "comparison_rhs": rhs,
                                     "pair_capacity_lower_bound_already_violates_bound": True})
                    break
            else:
                raise VerificationError((kind, C, "no pair growth example"))
    return {
        "pair_deadline_squared_asymptotic": "B(x)^2/x^3 -> 1/3",
        "j_simple_deadline_squared_asymptotic": "U(x)^2/x^3 -> 1/3",
        "same_leading_growth_as_unrestricted_deadline": True,
        "type_oldest_j1_delay": "kappa(J_b)=b=m(J_b)+1",
        "uniform_additive_pair_delay_bound_exists_within_j_simple": False,
        "uniform_linear_pair_layer_bound_exists_within_j_simple": False,
        "samples": samples,
        "finite_pair_bound_counterexamples": examples,
        "asymptotic_proof_depends_on_finite_samples": False,
    }


def build_analysis() -> dict:
    max_layer = j_simple_deadline(MAX_COHORT)
    assignment = j_simple_oldest_assignment(max_layer)
    cohorts, coverage = cohort_certificate(assignment)
    census = stable_census(assignment)
    targets = target_certificate(assignment)
    growth = growth_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-type-deadline-barrier-round115-v1",
            "round": 115, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "j_simple_full_assignment_constructed": True,
            "j_simple_pointwise_optimal_deadline_proved": True,
            "j_simple_unrestricted_deadline_dichotomy_proved": True,
            "j_simple_deadline_optimality_obstruction_proved": True,
            "pair_acceleration_within_j_simple_proved": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False,
            "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {
            "cohorts": [1, MAX_COHORT],
            "finite_assignment_layers": [1, max_layer],
            "stable_census_orders": [3, STABLE_MAX_ORDER],
            "direct_target_orders": [3, DIRECT_MAX_ORDER],
        },
        "definitions": {
            "j_simple": "every layer k>=2 has exactly one J base and k-2 pair bases",
            "pair_capacity": "sum_{k=2}^K(k-2)=C(K-1,2)",
            "pair_eligible_count": "C(x,3)",
            "pair_backlog_after_layer_k": "C(k-1,3)",
            "pair_deadline": "B(x)=min{K:C(K-1,2)>=C(x,3)}",
            "j_simple_deadline": "U(x)=max{x+1,B(x)}",
            "unrestricted_deadline": "L(x)=min{K:C(K,2)>=x+C(x,3)}",
            "slack": "H(x)=C(L(x),2)-E_x",
            "type_margin": "D(x)=L(x)-x-1",
            "dichotomy": "U=L if H>=D, and U=L+1 otherwise",
            "type_oldest": "J_b at layer b; oldest-first pairs in the remaining slots",
            "conditional_exponent": "n^2-2n-2(k-1)",
            "conditional_defect": "n+k-3",
        },
        "arbitrary_order_theorems": {
            "type_oldest_is_a_full_j_simple_assignment": True,
            "every_j_simple_assignment_has_completion_at_least_U_x": True,
            "type_oldest_attains_U_x_for_every_x": True,
            "U_x_is_L_x_or_L_x_plus_one": True,
            "equality_criterion_is_H_x_at_least_D_x": True,
            "no_j_simple_assignment_is_cohort_deadline_optimal": True,
            "first_strict_cohort_is_x_8": True,
            "pair_deadline_squared_limit_is_one_third": True,
            "j1_bases_can_all_have_delay_one": True,
            "pair_bases_in_j_simple_assignments_have_no_uniform_additive_delay_bound": True,
            "pair_bases_in_j_simple_assignments_have_no_uniform_linear_layer_bound": True,
            "j_simplicity_is_implied_by_actual_path_geometry": False,
            "type_oldest_determines_actual_target_rule": False,
        },
        "cohort_deadlines": cohorts,
        "coverage_summary": coverage,
        "type_oldest_assignment_through_layer_8": layer_sample(assignment),
        "stable_census": census,
        "target_certificate": targets,
        "growth_certificate": growth,
        "summary": {
            "cohorts_certified": MAX_COHORT,
            "maximum_unrestricted_deadline": acd.deadline_layer(MAX_COHORT),
            "maximum_j_simple_deadline": max_layer,
            "eligible_bases_fully_covered_through_cohort_50": acd.eligible_count(MAX_COHORT),
            "selected_bases_in_finite_assignment": afb.cumulative_quota(max_layer),
            "first_j_simple_deadline_obstruction_cohort": 8,
            "unrestricted_deadline_at_first_obstruction": 12,
            "j_simple_deadline_at_first_obstruction": 13,
            "pair_capacity_deficit_at_first_obstruction": 1,
            "cohorts_with_one_layer_penalty_through_50": coverage["cohorts_with_one_layer_penalty"],
            "stable_census_orders": STABLE_MAX_ORDER - 2,
            "direct_target_orders": DIRECT_MAX_ORDER - 2,
            "j_simple_and_cohort_deadline_optimal_compatible": False,
            "uniform_bounded_pair_delay_possible_within_j_simple": False,
            "uniform_linear_pair_bound_possible_within_j_simple": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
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
    result = build_analysis()
    text = json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
