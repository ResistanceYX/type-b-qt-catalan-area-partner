#!/usr/bin/env python3
"""Round 114: optimal cohort deadlines and forced superlinear acceleration.

For every deep-lift-stable full assignment, let M_kappa(x) be the last layer
used by bases whose earliest eligibility is at most x.  If E_x=x+C(x,3), then

    L(x) = min { K : C(K,2) >= E_x }

is a universal lower bound for M_kappa(x), and at least E_x-C(L(x)-1,2) such
bases must wait until layer L(x) or later.  Oldest-first attains M(x)=L(x)
for every x.  The quadratic/cubic comparison gives L(x)^2/x^3 -> 1/3, so no
full assignment has uniformly bounded additive delay or a uniform linear
upper bound in the earliest eligible layer.

Cohort-deadline optimality rejects the Round-113 cross-cohort J_2/J_3 swap,
but it is still not unique.  Permuting layer labels inside one eligibility
cohort preserves every cohort completion time.  In particular, exchanging
J_4 and P_(3;2,3) between layers three and four gives a second optimal full
assignment and changes an order-five target.  All exponents remain
conditional; no actual target statistic is identified.  The main build reads
no saved targets and uses no solver.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

from typeb.rowmotion import area_four_full_assignment_backlog as afb

Base = afb.Base
Partition = afb.Partition
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四资格截止加速.json"
MAX_COHORT = 50
DIRECT_MAX_ORDER = 12
STABLE_MAX_ORDER = 24
PERMUTATION_FORMULA_MAX_COHORT = 10
PERMUTATION_ENUMERATION_MAX_COHORT = 4


class VerificationError(ValueError):
    """A deadline, assignment, growth, target, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_cohort(x: int) -> None:
    require(type(x) is int and x >= 1, x)


def eligible_count(x: int) -> int:
    validate_cohort(x)
    return afb.eligible_count(x)


def newborn_count(x: int) -> int:
    validate_cohort(x)
    return afb.newborn_count(x)


def deadline_layer(x: int) -> int:
    """Least K for which the first K layer quotas can cover cohorts 1..x."""
    E = eligible_count(x)
    lo, hi = 1, 1
    while afb.cumulative_quota(hi) < E:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if afb.cumulative_quota(mid) >= E:
            hi = mid
        else:
            lo = mid + 1
    require(afb.cumulative_quota(lo - 1) < E <= afb.cumulative_quota(lo),
            (x, E, lo))
    return lo


def radical_deadline_layer(x: int) -> int:
    """Integer evaluation of ceil((1+sqrt(1+8E_x))/2), without floats."""
    discriminant = 1 + 8 * eligible_count(x)
    root = math.isqrt(discriminant)
    if root * root == discriminant:
        value = (root + 2) // 2
    else:
        value = (root + 1) // 2 + 1
    require(value == deadline_layer(x), (x, value, deadline_layer(x)))
    return value


def forced_waiting_count(x: int) -> int:
    """Minimum cohort-<=x bases still unassigned before the optimal deadline."""
    L = deadline_layer(x)
    value = eligible_count(x) - afb.cumulative_quota(L - 1)
    require(value > 0, (x, L, value))
    return value


def assignment_locations(assignment: list[list[Base]]) -> dict[Base, int]:
    locations: dict[Base, int] = {}
    for k, layer in enumerate(assignment, 1):
        require(len(layer) == k - 1, (k, len(layer)))
        for base in layer:
            require(base not in locations, ("base collision", base))
            require(afb.minimum_layer(base) <= k, (base, k))
            locations[base] = k
    require(len(locations) == afb.cumulative_quota(len(assignment)),
            (len(assignment), len(locations)))
    return locations


def cross_cohort_swap_assignment(oldest: list[list[Base]]) -> list[list[Base]]:
    """The Round-113 J_2/J_3 exchange, between eligibility cohorts one and two."""
    require(len(oldest) >= 4, len(oldest))
    result = [list(layer) for layer in oldest]
    require(result[1] == [afb.j1(2)] and
            result[2] == [afb.j1(3), afb.j1(4)], result[:3])
    result[1] = [afb.j1(3)]
    result[2] = [afb.j1(2), afb.j1(4)]
    require(afb.minimum_layer(afb.j1(3)) == 2 and
            afb.minimum_layer(afb.j1(2)) <= 3, "cross-cohort eligibility")
    return result


def within_cohort_swap_assignment(oldest: list[list[Base]]) -> list[list[Base]]:
    """Exchange J_4 and P_(3;2,3), both in earliest-eligibility cohort three."""
    require(len(oldest) >= 4, len(oldest))
    result = [list(layer) for layer in oldest]
    j3, j4, j5 = afb.j1(3), afb.j1(4), afb.j1(5)
    p3, p4 = afb.pair(3, 2, 3), afb.pair(4, 2, 3)
    require(result[2] == [j3, j4] and result[3] == [p3, j5, p4], result[:4])
    require(afb.minimum_layer(j4) == afb.minimum_layer(p3) == 3,
            "the exchanged bases must lie in the same eligibility cohort")
    result[2] = [j3, p3]
    result[3] = [j4, j5, p4]
    return result


def completion_layer(locations: dict[Base, int], x: int) -> int:
    cohort = afb.eligible_bases(x)
    missing = [base for base in cohort if base not in locations]
    require(not missing, (x, "missing bases", missing[:3]))
    return max(locations[base] for base in cohort)


def cohort_certificate(oldest: list[list[Base]], within: list[list[Base]],
                       cross: list[list[Base]]) -> tuple[list[dict], dict]:
    locations = {
        "oldest_first": assignment_locations(oldest),
        "within_cohort_J4_P3_swap": assignment_locations(within),
        "cross_cohort_J2_J3_swap": assignment_locations(cross),
    }
    unions = [set(rows) for rows in locations.values()]
    require(unions[0] == unions[1] == unions[2], "assignment base unions differ")
    eligible_through_max = set(afb.eligible_bases(MAX_COHORT))
    require(eligible_through_max <= unions[0], "finite full-coverage check failed")
    rows = []
    first_cross_failure = None
    for x in range(1, MAX_COHORT + 1):
        E = eligible_count(x)
        L = deadline_layer(x)
        before = afb.cumulative_quota(L - 1)
        at = afb.cumulative_quota(L)
        completions = {name: completion_layer(place, x)
                       for name, place in locations.items()}
        require(completions["oldest_first"] == L, (x, "oldest not optimal"))
        require(completions["within_cohort_J4_P3_swap"] == L,
                (x, "within-cohort swap not optimal"))
        if completions["cross_cohort_J2_J3_swap"] != L and first_cross_failure is None:
            first_cross_failure = x
        rows.append({
            "cohort_x": x,
            "eligible_count_E_x": E,
            "newborn_count_N_x": newborn_count(x),
            "universal_deadline_L_x": L,
            "radical_deadline_matches": radical_deadline_layer(x) == L,
            "quota_before_deadline": before,
            "quota_at_deadline": at,
            "forced_waiting_before_deadline": E - before,
            "slack_at_deadline": at - E,
            "oldest_first_completion": completions["oldest_first"],
            "within_cohort_swap_completion": completions["within_cohort_J4_P3_swap"],
            "cross_cohort_swap_completion": completions["cross_cohort_J2_J3_swap"],
            "oldest_first_is_optimal": True,
            "within_cohort_swap_is_optimal": True,
            "cross_cohort_swap_is_optimal": completions["cross_cohort_J2_J3_swap"] == L,
        })
        require(rows[-1]["forced_waiting_before_deadline"] == forced_waiting_count(x), x)
    require(first_cross_failure == 1, first_cross_failure)
    require(rows[0]["cross_cohort_swap_completion"] == 3 and
            rows[0]["universal_deadline_L_x"] == 2, rows[0])
    summary = {
        "cohorts_checked": MAX_COHORT,
        "eligible_bases_in_largest_checked_union": len(eligible_through_max),
        "selected_bases_in_each_finite_assignment": len(unions[0]),
        "maximum_optimal_deadline": deadline_layer(MAX_COHORT),
        "oldest_first_pointwise_optimal": True,
        "within_cohort_swap_pointwise_optimal": True,
        "cross_cohort_swap_first_optimality_failure": first_cross_failure,
        "finite_checks_reinforce_but_do_not_replace_arbitrary_order_proof": True,
    }
    return rows, summary


def layer_sample(assignment: list[list[Base]], through: int = 5) -> list[dict]:
    return [{"k": k, "bases": [afb.base_record(base) for base in assignment[k - 1]]}
            for k in range(1, through + 1)]


def stable_census(oldest: list[list[Base]], within: list[list[Base]],
                  cross: list[list[Base]]) -> list[dict]:
    assignments = (("oldest_first", oldest),
                   ("within_cohort_J4_P3_swap", within),
                   ("cross_cohort_J2_J3_swap", cross))
    census = []
    for n in range(3, STABLE_MAX_ORDER + 1):
        direct = afb.direct_deep_targets(n) if n <= DIRECT_MAX_ORDER else None
        expected_total = math.comb(n - 2, 2)
        for name, assignment in assignments:
            targets = []
            for k in range(1, n - 1):
                layer_targets = [afb.base_target(n, base) for base in assignment[k - 1]]
                require(len(layer_targets) == k - 1, (name, n, k))
                targets.extend(layer_targets)
            require(len(targets) == expected_total and len(set(targets)) == expected_total,
                    (name, n, len(targets)))
            if direct is not None:
                require(set(targets) <= direct, (name, n, "outside direct deep class"))
        census.append({"n": n, "stable_layers": n - 2,
                       "selected_target_total_per_assignment": expected_total,
                       "all_targets_distinct_per_assignment": True,
                       "direct_deep_membership_checked_for_all_three": direct is not None})
    return census


def target_alternatives(oldest: list[list[Base]], within: list[list[Base]],
                        cross: list[list[Base]]) -> dict:
    order4 = []
    for name, assignment in (("oldest_first", oldest),
                             ("within_cohort_J4_P3_swap", within),
                             ("cross_cohort_J2_J3_swap", cross)):
        base = assignment[1][0]
        target = afb.base_target(4, base)
        order4.append({"assignment": name, "base": afb.base_record(base),
                       "target": list(target),
                       "conditional_second_exponent": afb.layer_exponent(4, 2),
                       "conditional_size_defect": afb.layer_defect(4, 2),
                       "cohort_deadline_optimal": name != "cross_cohort_J2_J3_swap"})
    require(order4[0]["target"] == order4[1]["target"] == [6, 5, 1] and
            order4[2]["target"] == [6, 3, 2, 1], order4)
    deep4 = afb.direct_deep_targets(4)
    require(len(deep4) == 2 and {tuple(row["target"]) for row in order4} == deep4,
            deep4)

    order5 = []
    for name, assignment in (("oldest_first", oldest),
                             ("within_cohort_J4_P3_swap", within)):
        targets = [afb.base_target(5, base) for base in assignment[2]]
        order5.append({"assignment": name, "layer": 3,
                       "targets": [list(target) for target in targets],
                       "conditional_second_exponent": afb.layer_exponent(5, 3),
                       "conditional_size_defect": afb.layer_defect(5, 3),
                       "cohort_deadline_optimal": True})
    require(order5[0]["targets"] == [[8, 7, 3, 2, 1], [8, 5, 4, 3, 1]] and
            order5[1]["targets"] == [[8, 7, 3, 2, 1], [8, 7, 4, 2]], order5)
    require(order5[0]["targets"] != order5[1]["targets"], "order-five swap had no effect")
    deep5 = afb.direct_deep_targets(5)
    require(len(deep5) == 4 and
            {tuple(target) for row in order5 for target in row["targets"]} <= deep5,
            deep5)
    return {
        "order_4": {
            "deep_class_total": len(deep4), "alternatives": order4,
            "deadline_optimal_rules_conditionally_select": [6, 5, 1],
            "cross_cohort_swap_is_excluded_by_deadline_optimality": True,
            "actual_target_choice_proved": False,
        },
        "order_5": {
            "deep_class_total": len(deep5), "layer": 3,
            "optimal_assignment_alternatives": order5,
            "deadline_optimal_assignment_is_unique": False,
            "actual_target_choice_proved": False,
        },
    }


def permutation_certificate(oldest: list[list[Base]]) -> list[dict]:
    locations = assignment_locations(oldest)
    rows = []
    for m in range(1, PERMUTATION_FORMULA_MAX_COHORT + 1):
        cohort = afb.newborn_bases(m)
        slots = [locations[base] for base in cohort]
        multiplicities = Counter(slots)
        numerator = math.factorial(len(cohort))
        denominator = math.prod(math.factorial(value) for value in multiplicities.values())
        variants = numerator // denominator
        require(numerator % denominator == 0, (m, numerator, denominator))
        row = {
            "cohort": m, "cohort_size": len(cohort),
            "layer_multiplicities": [{"layer": layer, "count": count}
                                     for layer, count in sorted(multiplicities.items())],
            "distinct_assignments_generated_by_within_cohort_permutations": variants,
            "formula": "N_m! / product_k a_(m,k)!",
            "all_preserve_eligibility_quotas_coverage_and_every_cohort_completion": True,
            "not_a_count_of_all_optimal_assignments": True,
        }
        if m <= PERMUTATION_ENUMERATION_MAX_COHORT:
            unique_sequences = set(itertools.permutations(slots))
            require(len(unique_sequences) == variants, (m, len(unique_sequences), variants))
            for sequence in unique_sequences:
                require(all(layer >= m for layer in sequence), (m, sequence))
                require(Counter(sequence) == multiplicities, (m, sequence))
            row["finite_permutations_explicitly_enumerated"] = len(unique_sequences)
        else:
            row["finite_permutations_explicitly_enumerated"] = 0
        rows.append(row)
    require([row["distinct_assignments_generated_by_within_cohort_permutations"]
             for row in rows[:4]] == [1, 1, 2, 6], rows[:4])
    require(rows[2]["layer_multiplicities"] ==
            [{"layer": 3, "count": 1}, {"layer": 4, "count": 1}], rows[2])
    return rows


def growth_certificate() -> dict:
    samples = []
    for x in (1, 2, 3, 4, 5, 10, 20, 30, 40, 50):
        L = deadline_layer(x)
        ratio = Fraction(L * L, x ** 3)
        samples.append({"x": x, "L_x": L,
                        "L_x_squared_over_x_cubed": str(ratio),
                        "L_x_squared_over_x_cubed_float_for_display_only": float(ratio)})
    examples = []
    for kind, constants in (("additive", (1, 2, 4)),
                            ("multiplicative", (1, 2))):
        for C in constants:
            for x in range(1, MAX_COHORT + 1):
                L = deadline_layer(x)
                violated = L > x + C if kind == "additive" else L > C * x
                if violated:
                    examples.append({"bound_kind": kind, "constant_C": C,
                                     "first_x_in_certified_range": x, "L_x": L,
                                     "comparison_rhs": x + C if kind == "additive" else C * x,
                                     "universal_lower_bound_already_violates_bound": True})
                    break
            else:
                raise VerificationError((kind, C, "no certified growth example"))
    return {
        "exact_asymptotic": "L(x)/x^(3/2) -> 1/sqrt(3)",
        "equivalent_squared_limit": "L(x)^2/x^3 -> 1/3",
        "universal_completion_liminf": "liminf M_kappa(x)/x^(3/2) >= 1/sqrt(3)",
        "oldest_and_within_cohort_swap_limit": "M(x)/x^(3/2) -> 1/sqrt(3)",
        "samples": samples,
        "finite_bound_counterexamples": examples,
        "uniform_additive_delay_bound_exists_for_any_full_assignment": False,
        "uniform_linear_in_earliest_layer_bound_exists_for_any_full_assignment": False,
        "asymptotic_proof_depends_on_finite_samples": False,
    }


def build_analysis() -> dict:
    max_layer = deadline_layer(MAX_COHORT)
    oldest = afb.oldest_first_assignment(max_layer)
    within = within_cohort_swap_assignment(oldest)
    cross = cross_cohort_swap_assignment(oldest)
    cohorts, coverage_summary = cohort_certificate(oldest, within, cross)
    census = stable_census(oldest, within, cross)
    alternatives = target_alternatives(oldest, within, cross)
    permutations = permutation_certificate(oldest)
    growth = growth_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-cohort-deadline-acceleration-round114-v1",
            "round": 114, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "universal_cohort_deadline_proved": True,
            "oldest_first_pointwise_deadline_optimal_proved": True,
            "forced_superlinear_acceleration_proved": True,
            "within_cohort_permutation_freedom_proved": True,
            "second_deadline_optimal_assignment_constructed": True,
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
            "permutation_formula_cohorts": [1, PERMUTATION_FORMULA_MAX_COHORT],
            "permutation_enumeration_cohorts": [1, PERMUTATION_ENUMERATION_MAX_COHORT],
        },
        "definitions": {
            "eligible_count": "E_x=x+C(x,3)",
            "newborn_count": "N_x=1+C(x-1,2)",
            "cohort_completion": "M_kappa(x)=max{kappa(base): minimum_layer(base)<=x}",
            "universal_deadline": "L(x)=min{K:C(K,2)>=E_x}=ceil((1+sqrt(1+8E_x))/2)",
            "forced_waiting": "at least E_x-C(L(x)-1,2)>0 bases have layer>=L(x)",
            "deadline_optimal": "M_kappa(x)=L(x) for every x",
            "oldest_first": "Round-113 oldest-first full assignment",
            "within_cohort_swap": "exchange J_4 and P_(3;2,3) between layers 3 and 4",
            "cross_cohort_swap": "Round-113 exchange of J_2 and J_3 between layers 2 and 3",
            "conditional_exponent": "n^2-2n-2(k-1)",
            "conditional_defect": "n+k-3",
        },
        "arbitrary_order_theorems": {
            "every_full_assignment_has_M_kappa_x_at_least_L_x": True,
            "oldest_first_attains_every_universal_cohort_deadline": True,
            "deadline_squared_asymptotic": "L(x)^2/x^3 -> 1/3",
            "no_full_assignment_has_uniformly_bounded_additive_delay": True,
            "no_full_assignment_has_uniform_linear_layer_bound_in_earliest_eligibility": True,
            "cross_cohort_J2_J3_swap_is_not_deadline_optimal": True,
            "within_cohort_layer_label_permutations_preserve_deadline_optimality": True,
            "at_least_two_pointwise_deadline_optimal_full_assignments_exist": True,
            "deadline_optimality_determines_actual_target_rule": False,
        },
        "cohort_deadlines": cohorts,
        "coverage_summary": coverage_summary,
        "assignment_samples_through_layer_5": {
            "oldest_first": layer_sample(oldest),
            "within_cohort_J4_P3_swap": layer_sample(within),
            "cross_cohort_J2_J3_swap": layer_sample(cross),
        },
        "stable_census_shared_counts": census,
        "target_alternatives": alternatives,
        "within_cohort_permutation_certificates": permutations,
        "growth_certificate": growth,
        "summary": {
            "cohorts_certified": MAX_COHORT,
            "maximum_cohort_deadline": max_layer,
            "eligible_bases_fully_covered_through_cohort_50": eligible_count(MAX_COHORT),
            "deadline_optimal_assignments_explicitly_constructed": 2,
            "cross_cohort_swap_first_optimality_failure": 1,
            "order_4_deadline_optimal_alternative": [6, 5, 1],
            "order_5_deadline_optimal_target_patterns": 2,
            "within_cohort_permutation_variants_at_cohort_10":
                permutations[-1]["distinct_assignments_generated_by_within_cohort_permutations"],
            "stable_census_orders": STABLE_MAX_ORDER - 2,
            "direct_target_orders": DIRECT_MAX_ORDER - 2,
            "uniform_additive_delay_possible": False,
            "uniform_linear_layer_bound_possible": False,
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
